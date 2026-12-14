(** Native source elaboration from the original sixteen rules to the six
    scoped manuscript rules. Grades come from supplied or reconstructed
    formation proofs of the displayed classifier. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax Context.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation HereditaryEvaluation.
From ManuscriptSourceDecoration Require Import SourceCut Formation Regular SourceEquations Coherence Substitution TaggedEquality.

Definition faithful {n} (G : Ctx nat n) (D : telescope n) :=
  forall i a (P : E.typ G (Context.index G i) (𝓤 a)),
     (ScopedEvaluation.grade D i = a) * (lookup D i = tag P).

Definition weakening_alignment n (G : Ctx nat n) A : aligned G (Context.cons G A) fsucc :=
  fun i => identical _.

Definition under_binder n (G : Ctx nat n) D A a (domain : E.typ G A (𝓤 a))
 (H : faithful G D) : faithful (Context.cons G A) (extend D (tag domain) a).
Proof.
  intros i b F; dependent elimination i as [fzero|fsucc i].
  - destruct (compare_renaming _ _ _ _ domain _ _ _ (weakening_alignment _ G A)
                _ _ F eq_refl) as [E V].
    split; [apply (sort_indices _ _ _ E)|exact V].
  - destruct (lookup_formed (ctx_of domain) i) as [c K].
    destruct (H i c K) as [C T].
    destruct (compare_renaming _ _ _ _ K _ _ _ (weakening_alignment _ G A)
                _ _ F eq_refl) as [E V].
    change ((ScopedEvaluation.grade D i = b) * (ren fsucc (lookup D i) = tag F))%type.
    split; [rewrite C;apply (sort_indices _ _ _ E)|rewrite T;exact V].
Defined.

Theorem lift_typing n (G : Ctx nat n) s T (p : E.typ G s T) :
 forall D, faithful G D -> forall g (F : E.typ G T (𝓤 g)),
 judgment D (tag p) (tag F) g.
Proof.
  induction p; intros D H g F.
  - destruct (inspect _ _ _ _ F) as [E V]; apply sort_indices in E; subst g.
    rewrite V; apply ax_sort.
  - destruct (H i g F) as [I V]; rewrite <-V,<-I; apply ax_var.
  - destruct (inspect _ _ _ _ F) as [E V]; apply sort_indices in E; subst g.
    rewrite V; apply ax_product.
  - pose (formed := E.typ_product G A B a b p1 p2).
    destruct (compare _ _ _ _ formed _ _ F (corresponding_self _ G)) as [E V].
    apply sort_indices in E; subst g; rewrite <-V; apply intro_abs.
    exact (IHp3 _ (under_binder _ _ _ _ _ p1 H) b p2).
  - destruct (regular p1) as [c K]; destruct (inspect _ _ _ _ K) as [a [b [AD [BD [RC V]]]]].
    apply sort_indices in RC; subst c.
    pose proof (IHp1 D H _ K) as Fun; rewrite V in Fun.
    pose proof (IHp2 D H _ AD) as Arg.
    destruct (beta_tags _ _ _ _ _ _ BD p2 _ F) as [C T].
    apply sort_indices in C; subst g; rewrite <-T; eapply elim_app; eassumption.
  - pose (L:=left (ends e)); pose (R:=right (ends e)).
    pose proof (fst (compare _ _ _ _ R _ _ F (corresponding_self _ G))) as C; apply sort_indices in C; subst g.
    eapply convert; [exact (IHp D H a L)|].
    exact (tagged_equality _ _ _ _ _ e _ _ _ _ L F (corresponding_self _ G) (corresponding_self _ G)).
Defined.

Definition bottom_formation : E.typ ε (Π (𝓤 0) (var fzero)) (𝓤 1).
Proof.
  exact (E.typ_product _ _ _ 0 0 (E.typ_sort ε 0 E.wf_empty)
    (E.typ_variable _ fzero (E.wf_extend ε (𝓤 0) 0 (E.typ_sort ε 0 E.wf_empty)))).
Defined.

Theorem source_bottom_empty s (p : E.typ ε s (Π (𝓤 0) (var fzero))) : False.
Proof.
  assert (H : faithful ε empty) by (intros i; inversion i).
  exact (closed_bottom_empty (tag p) (lift_typing _ _ _ _ p empty H 1 bottom_formation)).
Qed.

Print Assumptions lift_typing.
Print Assumptions source_bottom_empty.
