(** Bounded division for factor certificates in arbitrary original-EA
    models. The induction parameter is the dividend, including when its
    value is nonstandard. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring.
From Pi1Limits Require Export FiniteCostPackRows.
Import ListNotations.
Open Scope pack_scope.
Unset Implicit Arguments.

Definition euclid dividend divisor q r :=
 both (equal dividend (add (mul q divisor) r)) (order (succ r) divisor).
Definition division_test :=
 some (Var 0) (some (Var 1) (euclid (Var 2) (Var 3) (Var 1) (Var 0))).

Section Division.
Context {M:ea_rel_structure} (classic:h_classical) (hm:er_model M).
Add Ring division_ring : (semiring classic hm).
Local Abbreviation E := (@expr M).
Local Abbreviation next := (@unary M 0%nat).
Local Abbreviation chain := (trans classic hm).
Definition exact (b f q r:E) := b==q*f+r /\ next r<=f.

Theorem divide (f:E) (positive:1<=f) : forall b:E,
 exists q,q<=b /\ exists r,r<=b /\ exact b f q r.
Proof.
 apply (induction classic hm division_test [f]);[reflexivity|intros;reflexivity| |].
 - exists 0; split;[apply refl;assumption|]. exists 0;split;[apply refl;assumption|].
   split;[ring|exact positive].
 - intros b [q [qs [r [rs [eqn small]]]]].
   destruct (discrete classic hm _ _ small) as [last|more].
   + exists (next q);split;[apply (proj2 (successor_order classic hm _ _)),qs|].
     exists 0;split;[apply zero_le;assumption|]. split;[|exact positive].
     setoid_rewrite (succ_plus hm b);setoid_rewrite (succ_plus hm q);setoid_rewrite eqn.
     setoid_rewrite (succ_plus hm r) in last.
     setoid_replace ((q*f+r)+1) with (q*f+(r+1)) by ring;setoid_rewrite last;ring.
   + exists q;split;[exact (chain _ _ _ qs (next_ge classic hm b))|].
     exists (next r);split;[apply (proj2 (successor_order classic hm _ _)),rs|].
     split;[|exact more]. setoid_rewrite (succ_plus hm b);setoid_rewrite (succ_plus hm r);
       setoid_rewrite eqn;ring.
Qed.

Lemma no_carry (f q r j:E) (small:next r<=f) (gap:next q<=j) :
 next(q*f+r)<=j*f.
Proof.
 eapply chain;[|apply le_times;try assumption;exact gap].
 setoid_rewrite (succ_plus hm (q*f+r));setoid_rewrite (succ_plus hm q).
 setoid_replace ((q*f+r)+1) with (q*f+(r+1)) by ring.
 setoid_replace ((q+1)*f) with (q*f+f) by ring.
 apply (proj2 (le_add classic hm _ _ _));now setoid_rewrite <-(succ_plus hm r).
Qed.
Theorem unique (b f q r j s:E) (first:exact b f q r) (second:exact b f j s):
 q==j /\ r==s.
Proof.
 destruct first as [x rx],second as [y sy].
 assert (impossible:forall a u v z:E, b==a*f+u -> b==v*f+z -> next u<=f -> ~next a<=v).
 { intros a u v z old new paid gap. apply (succ_not classic hm b).
   pose proof (chain _ _ _ (no_carry f a u v paid gap) (lower classic hm (v*f) z)) as bad.
   now setoid_rewrite <-old in bad;setoid_rewrite <-new in bad. }
 assert (same_q:q==j).
 { destruct(le_total classic hm q j) as [l|l];destruct(discrete classic hm _ _ l) as [eqn|gap];
   [exact eqn|exfalso;eapply (impossible q r j s);eassumption|symmetry;exact eqn|
    exfalso;eapply (impossible j s q r);eassumption]. }
 split;[exact same_q|]. apply (cancel_add classic hm (j*f)).
 setoid_rewrite same_q in x;setoid_rewrite <-x;exact y.
Qed.
End Division.

Print Assumptions divide.
Print Assumptions unique.
