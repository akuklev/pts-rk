(** The active degree of the initial manuscript evaluator is read from the
    original source lambda premises, including lambdas that are returned later. *)
From Stdlib Require Import Lia.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import ExplicitSourceRanks CertificateRankBounds.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation OriginalEndpoint ActiveLabels DegreePass PassBounds.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular SourceEquations Coherence Substitution TaggedEquality Elaboration.

Fixpoint marked_source {n G t T} (D : @E.typ n G t T) : marked n :=
  match D with
  | E.typ_sort _ i _ => msort i
  | E.typ_variable _ i _ => mvar i
  | E.typ_product _ _ _ a b F K => mpi a b (tag F) (tag K)
  | E.typ_lambda _ _ _ _ a b F _ P => mlam a b (tag F) (marked_source P)
  | E.typ_application _ _ _ _ _ F A => mapp (marked_source F) (marked_source A)
  | E.typ_conversion _ _ _ _ _ P _ => marked_source P
  end.

Lemma marked_tag n (G : Ctx nat n) t T (p : E.typ G t T) : subject (marked_source p) = tag p.
Proof. induction p; simpl; congruence. Qed.

Lemma source_subject n (G : Ctx nat n) t T (p : E.typ G t T) : forget (tag p) = t.
Proof. induction p; simpl; congruence. Qed.

Theorem literal_bound n (G : Ctx nat n) t T (p : E.typ G t T) :
 Nat.max (head (marked_source p)) (peak (marked_source p)) <= S (ExplicitSourceRanks.typing_literals p).
Proof.
  induction p; cbn [marked_source ExplicitSourceRanks.typing_literals head peak];
    unfold ExplicitSourceRanks.instance_literals,CertificateRankBounds.maximum in *;
    cbn [List.fold_right] in *; unfold rank in *; lia.
Qed.

Theorem marked_typing n (G : Ctx nat n) s T (p : E.typ G s T) :
 forall D, faithful G D -> forall g (F : E.typ G T (𝓤 g)),
 typed D (marked_source p) (tag F) g.
Proof.
  induction p; intros D H g F.
  - destruct (inspect _ _ _ _ F) as [E V]; apply sort_indices in E; subst g; rewrite V; apply ax_sort.
  - destruct (H i g F) as [I V]; rewrite <-V,<-I; apply ax_var.
  - destruct (inspect _ _ _ _ F) as [E V]; apply sort_indices in E; subst g; rewrite V; apply ax_product.
  - pose (formed := E.typ_product G A B a b p1 p2).
    destruct (compare _ _ _ _ formed _ _ F (corresponding_self _ G)) as [E V].
    apply sort_indices in E; subst g; rewrite <-V.
    exists (tag p2); exact ((eq_refl, IHp3 _ (under_binder _ _ _ _ _ p1 H) b p2), identical _).
  - destruct (regular p1) as [c K]; destruct (inspect _ _ _ _ K) as [a [b [AD [BD [RC V]]]]].
    apply sort_indices in RC; subst c.
    pose proof (IHp1 D H _ K) as Fun; rewrite V in Fun.
    pose proof (IHp2 D H _ AD) as Arg.
    destruct (beta_tags _ _ _ _ _ _ BD p2 _ F) as [C T].
    apply sort_indices in C; subst g.
    exists a,(tag AD),(tag BD); split; [exact (Fun,Arg)|rewrite marked_tag,T;apply identical].
  - pose (L:=left (ends e)); pose (R:=right (ends e)).
    pose proof (fst (compare _ _ _ _ R _ _ F (corresponding_self _ G))) as C; apply sort_indices in C; subst g.
    eapply retarget; [exact (IHp D H a L)|].
    exact (tagged_equality _ _ _ _ _ e _ _ _ _ L F (corresponding_self _ G) (corresponding_self _ G)).
Defined.

Theorem normalization n (G : Ctx nat n) s T (p : E.typ G s T) D (H : faithful G D)
 g (F : E.typ G T (𝓤 g)) r (budget : S (ExplicitSourceRanks.typing_literals p) <= r) :
 let result := rounds r (marked_source p) in
 let k := count r (marked_source p) in
 (typed D result (tag F) g * (normal (subject result) = true) *
  trace (Bounds.tower r (Bounds.nodes s)) (tag p) k (subject result) *
  (k <= Bounds.tower r (2*Bounds.nodes s+1)))%type.
Proof.
  cbn zeta; pose proof (literal_bound _ _ _ _ p) as B.
  destruct (rounds_normal r _ _ D _ g (marked_typing _ _ _ _ p D H g F) ltac:(lia)) as [[K _] N].
  pose proof (rounds_trace _ r (marked_source p)) as L.
  pose proof (count_bound _ r (marked_source p)) as C.
  unfold mass,size in L,C; rewrite !marked_tag,source_subject in L,C; exact (((K,N),L),C).
Defined.

Print Assumptions literal_bound.
Print Assumptions normalization.
