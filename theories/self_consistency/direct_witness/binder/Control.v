(** The same accepted application may have a conversion at its operator
    proof root. A reader specialized to literal lambdas must distinguish it. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ElementaryArithmeticSyntax.
From DirectWitness Require Import Observation.
From DirectBinder Require Import Changed Expressions Decode.
Definition formation j := Source.typ_product ε dom (family j) 1 2
 (Source.typ_product ε (𝓤 0) (𝓤 0) 0 0
  (Source.typ_sort ε 0 Source.wf_empty)
  (Source.typ_sort _ 0 (Source.wf_extend ε (𝓤 0) 0 (Source.typ_sort ε 0 Source.wf_empty))))
 (Source.typ_product _ _ _ 1 0 (binder_sorted j) (return_sorted j)).
Definition converted j := Source.typ_conversion ε _ _ _ 2 (operator_source j)
 (Source.equal_reflexive ε _ _ (formation j)).
Definition application j e := Source.typ_application ε dom (Changed.family j) _ _
 (converted j) (typed_arg e).
Theorem accepted_but_unread j e :
 (exists w,Observation.accepts Observation.Published.ProofTrace
 (Observation.Check.quote (application j e)) w=true) /\
 Decode.from_number (Observation.Check.quote (application j e))=None.
Proof.
 split.
 - destruct (proj2 (Observation.Published.proof_trace_exact
  (ElementaryArithmeticSyntax.extend (Observation.Check.quote (application j e)) (fun _=>0)))
  (Observation.Check.quoted_proof_checked _ _ _ _ (application j e))) as [w ok].
   exists w; apply Observation.exact_eval; exact ok.
 - unfold Decode.from_number,Observation.Check.quote. rewrite ProofBinaryCodec.ProofBinaryCodec.roundtrip. reflexivity.
Qed.
Print Assumptions accepted_but_unread.
