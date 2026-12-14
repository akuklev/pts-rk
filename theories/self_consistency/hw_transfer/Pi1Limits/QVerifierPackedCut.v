(** All twelve externally denied registers are absolute on the initial
    semiring. The conventional proof word itself needs only two of them
    already in the cut: the radix and the quotient trace dividend. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories Hilbert HSetSemantics EARelationalSemantics
 EARelationalModelLaws EARelationalValueHelpers EANativeOrder EANativeCodingAlgebra
 EAPredicateNormalization EAPredicateCut.
From Pi1Limits Require Import QVerifierMatrix QVerifierSegment QVerifierReadback QVerifierTape.
From Pi1Limits Require ShortcutTuple ShortcutDenial.
From Pi1Reflection Require StandardPart.
Import ListNotations.
Unset Implicit Arguments.

Section Cut.
Context (M:ea_rel_structure) (classic:h_classical) (hm:er_model M).
Let A:=er_model_algebra M hm.
Lemma initial_quotient qp rho : er_formula_denote M rho (accepts qp) ->
 er_order M (rho 10) (rho 7).
Proof.
 intro run;destruct(er_zero_total M A) as [z hz].
 assert (start:er_formula_denote M rho (row (Var 7)(Var 8) zero (Var 10))).
 { apply(proj1(many M classic hm _ rho)run);cbn [In];tauto. }
 destruct(proj1(row_read M classic hm rho (Var 7)(Var 8) zero (Var 10) (rho 7)(rho 8) z (rho 10)
   (er_var_eval M A _ 7)(er_var_eval M A _ 8) hz (er_var_eval M A _ 10))start)
 as (si & p & m & _ & _ & _ & _ & q & prod & _ & _ & addend).
 exact(ean_add_lower_right M classic hm prod (rho 10) (rho 7) addend).
Qed.

Theorem packet_in_cut qp D (cut:semiring M D) rho
 (run:er_formula_denote M rho (accepts qp)) (rad:D(rho 9))(trace:D(rho 7)):D(rho 11).
Proof.
 assert (word:D(rho 10)) by (eapply initial;[exact cut|apply(initial_quotient qp rho run)|exact trace]).
 assert (eqn:er_formula_denote M rho (Eq (Var 11)(pairing (Var 9)(Var 10)))).
 { apply(proj1(many M classic hm _ rho)run);left;reflexivity. }
 destruct(er_term_total M A rho (pairing (Var 9)(Var 10))) as [v hv].
 pose proof(proj1(er_eq_values M A _ _ _ _ _ (er_var_eval M A _ 11) hv)eqn) as id.
 apply (inside M classic hm D cut (pairing (Var 9)(Var 10)) eq_refl rho).
 - intros i hi;change (((i =? 9)||(i =? 10)||((i =? 9)||(i =? 10))||(i =? 9))=true) in hi.
   repeat rewrite orb_true_iff in hi;repeat rewrite Nat.eqb_eq in hi.
   assert (cases:i=9 \/ i=10) by tauto;destruct cases as [a|a];rewrite a;assumption.
 - exact(proj2(er_term_output_proper M A rho _ _ _ id)hv).
Qed.

Definition slot i := if i <? 12 then i else 0.
Lemma slot_range i: slot i<12.
Proof. unfold slot;destruct(i<?12)eqn:E;[now apply Nat.ltb_lt|lia]. Qed.
Theorem absolute qp D (cut:semiring M D) (base:{x|D x}) rho
 (fit:epn_values_in M D 12 rho):
 exists sigma:er_valuation(segment M D base),
 (forall i,i<12 -> proj1_sig(sigma i)=rho i) /\
 (er_formula_denote (segment M D base) sigma (accepts qp) <-> er_formula_denote M rho (accepts qp)).
Proof.
 set(sigma:=fun i=>exist D (rho(slot i))(fit _ (slot_range i))).
 exists sigma;split;[intros i hi;change (rho(slot i)=rho i);unfold slot;now rewrite(proj2(Nat.ltb_lt _ _)hi)|].
 destruct(certified qp) as [_ [sc p]]. eapply iff_trans.
 - apply(agreement M classic hm D cut base _ (small qp) p sigma (fun i=>rho(slot i)));intro i;reflexivity.
 - assert (same:ren slot (accepts qp)=accepts qp).
   { rewrite ren_as_subst;rewrite <-(subst_id (accepts qp)) at 2;apply(subst_ext_scoped 12);[|exact sc].
     intros i hi;unfold slot;now rewrite(proj2(Nat.ltb_lt _ _)hi). }
   pose proof(er_formula_denote_ren M A rho slot (accepts qp)) as transport;rewrite same in transport.
   symmetry;exact transport.
Qed.
End Cut.

Definition denial qp:=epn_all 12 (Not(accepts qp)).
Definition padded qp:=ShortcutTuple.sentence 12 (accepts qp).
Theorem ordinary (classic:h_classical) qp:
 Provable TEA (Iff(StandardPart.flat(padded qp))(denial qp)).
Proof.
 destruct(certified qp) as [wf [sc _]].
 assert (bd:delta0b TEA (accepts qp)=true) by (apply delta0b_correct;split;[exact wf|apply small]).
 exact(ShortcutTuple.ordinary classic 12 (accepts qp) bd sc).
Qed.
Theorem pi1 qp : pi1_pred_sentenceb (padded qp)=true.
Proof.
 destruct(certified qp) as [wf [sc _]]. assert(bd:delta0b TEA (accepts qp)=true)
 by (apply delta0b_correct;split;[exact wf|apply small]).
 destruct(ShortcutTuple.syntax 12 _ bd sc) as [fw fs];exact(ShortcutDenial.accepted 12 _ fw fs).
Qed.
Print Assumptions initial_quotient.
Print Assumptions packet_in_cut.
Print Assumptions absolute.
Print Assumptions ordinary.
Print Assumptions pi1.
