(** The standard input is the original Prop-valued RankSorts judgment.
    Quoting its finite native proof is constructive. A raw equality
    certificate can visit an untypable term even at a closed conversion. *)
From PTSrk Require Import Syntax Typing Context Ranks AbstractRewriting Reduction DefEq
 Inversions Preservation.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy ExplicitJudgments.
From ManuscriptSourceDecoration Require SourceCut Regular Formation.
Import NativeProofCodes.NativeProofCodes.
Module E := ExplicitJudgments.ExplicitJudgments.

Theorem raw_certificate (t A : Term nat 0) :
 @Typing.typ nat RankSorts 0 ε t A -> exists p, check ε p = true /\ matches p t A.
Proof. apply certificate_complete. Qed.

Definition bad : Term nat 0 := app (𝓤 0) (𝓤 0).
Definition discard (u : Term nat 0) := app (lam (𝓤 0) (𝓤 0)) u.
Definition contract (u : Term nat 0) := Reduce (Contract (𝓤 0) (𝓤 0) u).
Definition middle := discard bad.
Definition path := Transitivity (Symmetry (contract bad)) (contract bad).
Definition raw_input := ConversionRule (𝓤 1) (𝓤 0) (𝓤 0) 0 (SortRule 1) (SortRule 0) path.

Theorem checked_detour :
 check ε raw_input = true /\ matches raw_input (𝓤 1) (𝓤 0) /\
 equality_target (Symmetry (contract bad)) = middle /\
 equality_source (contract bad) = middle.
Proof. repeat split; reflexivity. Qed.

Lemma rejected_argument A : ~ @Typing.typ nat RankSorts 0 ε bad A.
Proof.
 intros P. destruct (app_inversion RankSorts _ _ _ P) as [U [T [F _]]].
 destruct (𝓤_inversion RankSorts _ _ F) as [i [_ eq]].
 apply def_equiv_prop in eq as [r [l h]].
 apply rtc_Π_repr in l as [a [b ->]].
 inversion h; subst; match goal with H : step _ _ (𝓤 _) _ |- _ => inversion H end.
Qed.

Theorem midpoint_untypable A : ~ @Typing.typ nat RankSorts 0 ε middle A.
Proof.
 intro P. destruct (app_inversion RankSorts _ _ _ P) as [U [T [_ [arg _]]]].
 exact (rejected_argument U arg).
Qed.

Corollary no_literal_typed_edge g :
 ~ inhabited (E.equal ε (𝓤 0) middle (𝓤 g)).
Proof. intros [e]. exact (midpoint_untypable _ (proj1 (proj2 (E.equality_original _ _ _ _ _ e)))). Qed.

(** A sufficient local source theorem. Both inputs to this step are
    well-formed explicit data or one forward native contraction. *)
Definition typed_sort_step :=
 forall n (D : Ctx nat n) A B a, E.typ D A (𝓤 a) ->
 step nat n A B -> inhabited (E.equal D A B (𝓤 a)).

Lemma typed_path (one : typed_sort_step) n (D : Ctx nat n) A B a :
 A ↠ᵝ B -> E.typ D A (𝓤 a) -> inhabited (E.equal D A B (𝓤 a)).
Proof.
 intro path0. induction path0 as [x|x y z edge path1 ih]; intro p.
 - constructor. exact (E.equal_reflexive _ _ _ p).
 - destruct (one _ _ _ _ _ p edge) as [first].
   destruct (ih (Regular.right (Regular.ends first))) as [rest].
   constructor. exact (E.equal_transitive _ _ _ _ _ first rest).
Qed.

Theorem explicit_from_native (one : typed_sort_step) n (D : Ctx nat n) t A :
 @Typing.typ nat RankSorts n D t A -> E.wf D -> inhabited (E.typ D t A).
Proof.
 intro p. induction p; intro w.
 - change (ℓ' = 0) in H. subst. constructor. exact (E.typ_sort _ _ w).
 - destruct (IHp1 w) as [left].
   destruct (IHp2 (E.wf_extend _ _ _ left)) as [right].
   change (ℓ = Nat.max (S ℓₜ) ℓᵤ) in H. subst.
   constructor. exact (E.typ_product _ _ _ _ _ left right).
 - constructor. exact (E.typ_variable _ _ w).
 - destruct (IHp1 w) as [dom]. destruct (IHp2 (E.wf_extend _ _ _ dom)) as [body].
   destruct (Regular.regular body) as [b family].
   constructor. exact (E.typ_lambda _ _ _ _ _ _ dom family body).
 - destruct (IHp1 w) as [fn]. destruct (IHp2 w) as [arg].
   constructor. exact (E.typ_application _ _ _ _ _ fn arg).
 - destruct (IHp1 w) as [old]. destruct (IHp2 w) as [target].
   destruct (Regular.regular old) as [a src].
   apply def_equiv_prop in H as [z [l r]].
   destruct (typed_path one _ _ _ _ _ l src) as [left].
   destruct (typed_path one _ _ _ _ _ r target) as [right].
   assert (a = ℓ).
   { apply (equiv_𝓤_inversion (L:=nat) (n:=n) a ℓ).
     eapply uniqueness_of_typing; [exact (E.typing_original _ _ _ _ (Regular.right (Regular.ends left)))|
                                 exact (E.typing_original _ _ _ _ (Regular.right (Regular.ends right)))]. }
   subst. constructor. eapply E.typ_conversion; [exact old|].
   eapply E.equal_transitive; [exact left|eapply E.equal_symmetric;exact right].
Qed.

Print Assumptions raw_certificate.
Print Assumptions checked_detour.
Print Assumptions no_literal_typed_edge.
Print Assumptions explicit_from_native.
