(** P : Π X:U0.U0. Under a new binder k : Π _:U0.P U0, the
    application k (P U0) has classifier P U0. Both occurrences of
    P are live when P is replaced by the constant function returning Ui. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import NormalFormAlgebra StructuralCodes ExplicitProofChecker
 ExplicitRuleCodes ProofBinaryCodec ElementaryArithmeticSyntax InvariantObstructions.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Observation Concrete.
From DirectBinder Require Import Source.
Import Core CommonCodes.
Import ListNotations.
Local Abbreviation U := (𝓤 0).
Definition dom {n} : Term nat n := Π U U.
Section Examples.
Variable parameter : nat.
Definition image {n} (i:Fin n) := app (var i) (𝓤 parameter).
Definition binder {n} (i:Fin n) := Π U (image (fsucc i)).
Definition body := lam (binder (@fzero 0)) (app (var fzero) (image (fsucc fzero))).
Definition family := Π (binder (@fzero 0)) (image (fsucc fzero)).
Definition operator := lam dom body.
Definition action {n} (i:option nat) : Term nat (S n) :=
 match i with Some rank=>𝓤 rank | None=>var fzero end.
Definition level (i:option nat) := match i with Some rank=>rank | None=>parameter end.
Definition argument i : Term nat 0 := lam U (action i).
Definition input i := app operator (argument i).
Definition normal i : Term nat 0 := lam (Π U (𝓤 (level i))) (app (var fzero) (𝓤 (level i))).
Definition normal_type i : Term nat 0 := Π (Π U (𝓤 (level i))) (𝓤 (level i)).
Definition old_type i := subst family (argument i).

Definition image_typing n (G:Ctx nat n) i (ctx:Source.wf G) (h:G !! i=dom) :
 Source.typ G (image i) U.
Proof.
 pose proof (Source.typ_variable G i ctx) as pv. rewrite h in pv.
 exact (Source.typ_application G U U (var i) (𝓤 parameter) pv (Source.typ_sort G parameter ctx)).
Defined.
Definition wfP := Source.wf_extend ε dom 1 (Source.typ_product ε U U 0 0
 (Source.typ_sort ε 0 Source.wf_empty)
 (Source.typ_sort _ 0 (Source.wf_extend ε U 0 (Source.typ_sort ε 0 Source.wf_empty)))).
Definition binder_sorted := Source.typ_product _ U (image (fsucc fzero)) 0 0
 (Source.typ_sort _ 0 wfP)
 (image_typing _ _ (fsucc fzero) (Source.wf_extend _ U 0 (Source.typ_sort _ 0 wfP)) eq_refl).
Definition wfK := Source.wf_extend _ _ 1 binder_sorted.
Definition return_sorted := image_typing _ _ (fsucc fzero) wfK eq_refl.
Definition inner_app := Source.typ_application _ U (image (fsucc (fsucc fzero))) _ _
 (Source.typ_variable _ fzero wfK) return_sorted.
Definition operator_source := Source.typ_lambda ε dom family body 1 2
 (Source.typ_product ε U U 0 0 (Source.typ_sort ε 0 Source.wf_empty)
  (Source.typ_sort _ 0 (Source.wf_extend ε U 0 (Source.typ_sort ε 0 Source.wf_empty))))
 (Source.typ_product _ _ _ 1 0 binder_sorted return_sorted)
 (Source.typ_lambda _ _ _ _ 1 0 binder_sorted return_sorted inner_app).
Definition argument_source i : Source.typ ε (argument i) dom.
Proof. pose (ctx:=Source.wf_extend ε U 0 (Source.typ_sort ε 0 Source.wf_empty)).
 refine (Source.typ_lambda ε U U (action i) 0 0 (Source.typ_sort ε 0 Source.wf_empty)
 (Source.typ_sort _ 0 ctx) _). destruct i as [rank|].
 - exact (Source.typ_sort _ rank ctx).
 - exact (Source.typ_variable _ fzero ctx).
Defined.
Definition original i : Source.typ ε (input i) (old_type i) :=
 Source.typ_application ε dom family operator (argument i) operator_source (argument_source i).
Definition tree i := ExplicitProofChecker.quote_typing (original i).
Lemma checked_tree i : ExplicitProofChecker.check (tree i)=true.
Proof. apply ExplicitProofChecker.typing_quotation_checked. Qed.
Lemma positive i : exists w, Observation.accepts Observation.Published.ProofTrace
 (Observation.Check.quote (original i)) w=true.
Proof.
 destruct (proj2 (Observation.Published.proof_trace_exact
  (ElementaryArithmeticSyntax.extend (Observation.Check.quote (original i)) (fun _=>0)))
  (Observation.Check.quoted_proof_checked _ _ _ _ (original i))) as [w H].
 exists w; apply Observation.exact_eval; exact H.
Qed.
Lemma genuine_observation i : observed ε dom family operator (argument i).
Proof.
 destruct (positive i) as [w H].
 eapply (from_trace false _ w (tree i) _ _ _ _ _ _
   [ExplicitProofChecker.quote_typing operator_source;ExplicitProofChecker.quote_typing (argument_source i)]).
 - exact H.
 - apply ProofBinaryCodec.roundtrip.
 - apply here.
Qed.
Lemma spine_and_type i :
 NormalFormAlgebra.apply_nf 2 0 operator (argument i)=Some (normal i) /\
 NormalFormAlgebra.subst_nf 1 0 0 family (argument i)=Some (normal_type i).
Proof. destruct i; split; reflexivity. Qed.
Lemma source_original i : Typed ε (input i) (old_type i).
Proof. apply (proj1 (proj1 (proj2 Source.original_projection) _ _ _ _ (original i))). Qed.
End Examples.
Print Assumptions positive.
Print Assumptions genuine_observation.
Print Assumptions spine_and_type.
Print Assumptions source_original.
