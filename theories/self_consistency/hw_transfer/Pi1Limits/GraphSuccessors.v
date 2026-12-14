(** The inductive arithmetic route to the S compiler has only three fixed
    Hilbert inputs, one successor equation for each published H graph. *)
From Hw Require Import Theories Hilbert HFullNatGraphLaws.
From Pi1Limits Require RelativeAddComparison RelativeAddBounds RelativeCardGraphBase
 GraphLaws DirectNumbers.
Unset Implicit Arguments.

Theorem single
 (add:Provable TH hfg_add_successor_statement)
 (mul:Provable TH hfg_mul_successor_statement)
 (exp:Provable TH hfg_exp_successor_statement):DirectNumbers.produces false.
Proof.
 refine(GraphLaws.forward (GraphLaws.Build_recurrence_proofs (RelativeAddBounds.hilbert add)
    RelativeCardGraphBase.hilbert_mul_zero mul RelativeCardGraphBase.hilbert_exp_zero exp) _).
 intros B M hm l r cl cr empty one apart x y z nx ny nz.
 exact(RelativeAddComparison.addition B M hm add l r x y z cl cr apart nx ny nz).
Defined.
Print Assumptions single.
