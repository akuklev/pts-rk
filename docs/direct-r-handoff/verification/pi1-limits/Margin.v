(** Inspect both quantifier orders on the shared tuple and the original family. *)
From Stdlib Require Import Arith.PeanoNat.
From Hw Require Import Syntax Theories Hilbert HSetSemantics HSetoidSemantics
  FullNATInterpretation HFiniteMarginSemantics HFiniteMarginConsequence.
From CutTransfer Require Transfer.
From Pi1Limits Require RelativeDomain RelativeMatrix RelativeRecovery ConstructiveMargin.
Unset Implicit Arguments.

Theorem shared_tuple k q (wf : formula_wf TPred q = true)
    (scope : scoped k q = true) (small : bounded q) :
  (forall (B : Prop) M v, RelativeRecovery.laws B M ->
     (forall i, i < k -> forall n, RelativeDomain.margin B M n (v i)) ->
     RelativeRecovery.interpret B M v
       (hfm_matrix (full_nat_interpretation 0) q)) <->
  exists n, Provable TH (full_nat_translation n (hfm_prefix k q)).
Proof. apply ConstructiveMargin.exact_core; assumption. Qed.

Definition eventual k q (wf : formula_wf TPred q = true)
    (scope : scoped k q = true) (small : bounded q)
    (valid : forall (B : Prop) M v, RelativeRecovery.laws B M ->
       (forall i, i < k -> forall n, RelativeDomain.margin B M n (v i)) ->
       RelativeRecovery.interpret B M v
         (hfm_matrix (full_nat_interpretation 0) q)) :
  {n : nat & Transfer.family (full_nat_translation n (hfm_prefix k q))}.
Proof. exact (ConstructiveMargin.family k q wf scope small valid). Defined.
Print Assumptions shared_tuple.
Print Assumptions eventual.
