(** One original-EA number records exact quotient/remainder certificates
    for all positive divisors in a model interval. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring.
From Pi1Limits Require Import GroundEmitDivisionEA FiniteCostPackRows.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Definition key {M} (f q r:@expr M) := address f (address q r).
Definition tkey f q r := at_address f (at_address q r).
Definition key_test :=
 some (Var 1) (some (Var 3) (some (Var 4)
   (both (equal (Var 3) (tkey (Var 2) (Var 1) (Var 0)))
         (euclid (Var 5) (Var 2) (Var 1) (Var 0))))).

Section Ledger.
Context {M:ea_rel_structure} (classic:h_classical) (hm:er_model M).
Let A:=er_model_algebra M hm.
Local Abbreviation E := (@expr M).
Local Abbreviation next := (@unary M 0%nat).
Lemma paid_mask (B:E) p xs (small:delta0b TEA (formula_of p)=true):
 exists bits, bits<=power(next B) /\ forall a,a<=B ->
 (member a bits <-> holds (push a (environment xs)) p).
Proof.
 destruct (assignment hm xs) as [rho args].
 destruct (total hm (next B)) as [len hl].
 destruct (ecs_boolean_row_exists M classic hm (formula_of p) rho len small) as [b [paid read]].
 exists (lit b);split.
 - destruct (er_unary_total M A 1 len) as [cap exp]. apply (proj2 (orders hm (lit b) (power(next B)) b cap
     (er_eq_refl M A b) ltac:(exists len;auto))).
   destruct (ean_order_total M classic hm b cap);[assumption|exfalso;exact (paid cap exp H)].
 - intros a ab;destruct(total hm a)as [v hv].
   rewrite(member_values classic hm _ (lit b) v b hv (er_eq_refl M A b)),read.
   assert(fit:~er_order M len v).
   { intro bad. apply(succ_not classic hm B).
     eapply(trans classic hm);[apply(proj2(orders hm _ _ _ _ hl hv)),bad|exact ab]. }
   rewrite(sound classic hm p (push a(environment xs))(er_extend M v rho)
     ltac:(intros [|i];[exact hv|apply args]));tauto.
Qed.

Lemma key_bound f q r F b (hf:f<=F)(hq:q<=b)(hr:r<=b):
 @key M f q r<=key F b b.
Proof. unfold key;apply address_mon;[exact classic|exact hm|exact hf|now apply address_mon]. Qed.

Theorem batch (F b:E) : exists bits,bits<=power(next(key F b b)) /\
 (forall f q r, f<=F -> q<=b -> r<=b ->
   (member(key f q r)bits <-> GroundEmitDivisionEA.exact b f q r)) /\
 (forall f,f<=F -> 1<=f -> exists q,q<=b /\ exists r,r<=b /\ member(key f q r)bits).
Proof.
 destruct (paid_mask (key F b b) key_test [F;b] eq_refl) as [bits [size read]].
 assert (at_key:forall f q r,f<=F -> q<=b -> r<=b ->
   (member(key f q r) bits <-> GroundEmitDivisionEA.exact b f q r)).
 { intros f q r hf hq hr. rewrite (read _ (key_bound _ _ _ _ _ hf hq hr)).
   change ((exists x,x<=F /\ exists y,y<=b /\ exists z,z<=b /\
      key f q r==key x y z /\ GroundEmitDivisionEA.exact b x y z) <-> GroundEmitDivisionEA.exact b f q r).
   split;[|intro row;exists f;split;[exact hf|exists q;split;[exact hq|exists r;split;[exact hr|split;[reflexivity|exact row]]]]].
   intros [x [_ [y [_ [z [_ [eqn [value small]]]]]]]].
   destruct (injective classic hm _ _ _ _ eqn) as [fx inner].
   destruct (injective classic hm _ _ _ _ inner) as [qy rz].
   unfold GroundEmitDivisionEA.exact;now setoid_rewrite fx;setoid_rewrite qy;setoid_rewrite rz. }
 exists bits;split;[exact size|split;[exact at_key|]].
 intros f fit pos;destruct (GroundEmitDivisionEA.divide classic hm f pos b) as [q [qs [r [rs row]]]].
 exists q;split;[exact qs|exists r;split;[exact rs|now apply at_key]].
Qed.
End Ledger.

(** In the outer body the registers are dividend, maximum divisor. *)
Definition bill := exp2(succ(tkey (Var 1) (Var 0) (Var 0))).
Definition cells :=
 every (Var 2) (every (Var 2) (every (Var 3)
   (equiv (bit (tkey (Var 2) (Var 1) (Var 0)) (Var 3))
          (euclid (Var 4) (Var 2) (Var 1) (Var 0))))).
Definition available :=
 every (Var 2) (implies (order one (Var 0))
   (some (Var 2) (some (Var 3) (bit (tkey (Var 2) (Var 1) (Var 0)) (Var 3))))).
Definition produce := some bill (both cells available).
Definition sentence := All(All(formula_of produce)).
Lemma formed : closed sentence=true /\ formula_wf TEA sentence=true /\ delta0b TEA (formula_of produce)=true.
Proof. repeat split;reflexivity. Qed.

Theorem deduction (classic:h_classical) : Provable TEA sentence.
Proof.
 apply (@ea_model_semantic_completeness classic);[apply formed|apply formed|].
 intros M hm rho F b.
 set (env:=push(lit b)(push(lit F)(fun i=>lit(rho i)))).
 apply (proj1(sound classic hm produce env (er_extend M b (er_extend M F rho))
   ltac:(intros [|[|i]];apply er_eq_refl, er_model_algebra,hm))).
 destruct (batch classic hm (lit F) (lit b)) as [bits [size [rows availability]]].
 exists bits;split;[exact size|split].
 - intros f hf q hq r hr;exact(rows _ _ _ hf hq hr).
 - intros f hf pos;exact(availability f hf pos).
Qed.
Print Assumptions batch.
Print Assumptions deduction.
