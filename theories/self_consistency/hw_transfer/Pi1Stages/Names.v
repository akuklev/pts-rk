(** Every element admitted by the actual finite H natural-number guard has
    a unique standard ordinal name. Its remaining rank margin is measured
    in the original carrier V_(k+1). *)
From Stdlib Require Import Arith.PeanoNat Arith.Wf_nat Lia.
From Hw Require Import Theories HSetoidSemantics HSetoidFacts HInterpretation.
From AppendixA Require Import FiniteCodes FiniteModel.
From EqualityPatterns Require Ordinals.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Lemma member_power i x : member i x -> 2^i<=x.
Proof.
 intros bit;destruct (Nat.lt_ge_cases x (2^i));[|lia].
 pose proof(proj1(low_bits x i)H i bit);lia.
Qed.
Lemma rank_ordinal i : tower i<=ordinal i.
Proof.
 induction i;[reflexivity|]. cbn [tower].
 eapply Nat.le_trans;[apply Nat.pow_le_mono_r;[lia|exact IHi]|].
 apply member_power,ordinal_succ;now left.
Qed.

Section Names.
Variable k:nat.
Local Abbreviation M := (model k).

Lemma empty_code a (empty:hss_empty M a) : val k a=0.
Proof.
 apply Nat.le_antisymm;[apply subset_le|lia].
 intros i bit;exfalso.
 pose proof(member_smaller _ _ bit);pose proof(bound k a).
 pose proof(unbox k i ltac:(lia))as v.
 apply (empty (box k i));change(member(val k(box k i))(val k a));now rewrite v.
Qed.

Lemma successor_code a b i (step:hss_successor M b a)(old:val k b=ordinal i) :
 val k a=ordinal(S i).
Proof.
 apply Nat.le_antisymm;apply subset_le;intros x bit.
 - pose proof(member_smaller _ _ bit);pose proof(bound k a).
   assert(eq:val k(box k x)=x)by(apply unbox;lia).
   assert(inside:hs_membership M(box k x)a)by(change(member(val k(box k x))(val k a));now rewrite eq).
   destruct(proj1(step(box k x))inside)as [same|prev];apply ordinal_succ.
   + left;change(box k x=b)in same;now rewrite <-eq,same.
   + right;change(member(val k(box k x))(val k b))in prev;now rewrite eq,old in prev.
 - apply ordinal_succ in bit as [same|prev].
   + subst x;rewrite <-old;apply(proj2(step b));now left.
   + rewrite <-old in prev;pose proof(member_smaller _ _ prev);pose proof(bound k b).
     assert(eq:val k(box k x)=x)by(apply unbox;lia).
     rewrite <-eq;apply(proj2(step(box k x)));right.
     change(member(val k(box k x))(val k b));now rewrite eq.
Qed.

Lemma named a (natural:hss_nat M a) : exists i,val k a=ordinal i.
Proof.
 remember(val k a)as code eqn:size;revert a size natural.
 induction code using lt_wf_ind;intros a size [oa all].
 destruct(all a (or_intror eq_refl))as [[b [ob step]]|empty].
 - assert(mem:hs_membership M b a)by(apply(proj2(step b));now left).
   assert(sm:val k b<code)by(rewrite size;apply member_smaller,mem).
   assert(nb:hss_nat M b).
   { split;[exact ob|]. intros z [inside|same];apply all;left;
     [exact((proj1 oa)b mem z inside)|change(z=b)in same;now subst]. }
   destruct(H _ sm b eq_refl nb)as [i v];exists(S i);rewrite size;exact(successor_code a b i step v).
 - exists 0;rewrite size;exact(empty_code a empty).
Qed.

Lemma capacity m i a (initial:tower i<=val k a)(space:hss_rank_margin M m a) : i+m<=k.
Proof.
 revert i a initial space;induction m;intros i a initial space.
 - pose proof(bound k a);destruct(Nat.le_gt_cases i k);[lia|].
   pose proof(tower_mono (S k)i ltac:(lia));lia.
 - destruct space as [b [ab next]].
   assert(lower:tower(S i)<=val k b).
   { cbn [tower];eapply Nat.le_trans;[apply Nat.pow_le_mono_r;[lia|exact initial]|apply member_power,ab]. }
   specialize(IHm (S i)b lower next);lia.
Qed.

Theorem decode m rho (domain:hs_formula_denote M rho(h_nat_minus_template m)):
 exists i,i+m<=k /\ val k(rho 0)=ordinal i.
Proof.
 unfold h_nat_minus_template in domain;apply den_and in domain as [nat margin].
 apply Ordinals.nat_form in nat;apply Ordinals.margin_form in margin.
 destruct(named _ nat)as [i v];exists i;split;[|exact v].
 eapply (capacity m i (rho 0));[rewrite v;apply rank_ordinal|exact margin].
Qed.
End Names.
Print Assumptions named.
Print Assumptions decode.
