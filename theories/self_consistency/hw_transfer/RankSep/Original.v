(** Keep the previous domain on both sides of the test. Either parameter may
    be prescribed by an arbitrary numeral; the other and every observer vary. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require Branch.
From ClosedCut Require Stopped.
From ModelChoice Require Virtual.
From RankCut Require Standard.
From RankExt Require Gate.
From RankSep Require Import Rules Mask Edges Dyadic Domain Singleton Filter.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation rk := HierarchyTest.Readback.rank.
Definition env {n}(b r a h:term n):=set(set(set(set empty 0 b)1 r)2 a)3 h.
Lemma standard_base {n} G (b r:term n) a(cl:derives G(Virtual.closed Stopped.law))(nm:derives G(Gate.name b r)):
 derives G(read window(env b r(numeral a)(numeral(rk a)))(actual false)).
Proof. eapply(supply window _ (env b r(numeral a)(numeral(rk a))) G _ (on_interval false));repeat first [apply Forall_cons|apply Forall_nil];[exact(standard_range G (rk a)cl)|exact nm|exact(Gate.standard G a cl)]. Qed.
Definition put {n}(e:nat->term n)p:=set(set e 4(numeral p))5(numeral(rk p)).
Lemma power_rows {n} G s b (a h:term n)(cl:derives G(Virtual.closed Stopped.law))
 (e:=env(numeral b)(numeral(rk b))a h)(hit:derives G(read window e present)):
 derives G(read window(put e (2^b))(rows s)).
Proof. set(p:=2^b). set(c:=b+p+rk p). pose(w:=set(put e p)32(numeral c)).
 replace (read window(put e p)(rows s)) with (read window w(rows s)).
 2:{ apply agree;intros i free;unfold w,set;destruct(Nat.eqb_spec i 32);[subst;destruct s;discriminate|reflexivity]. }
 eapply(supply _ _ w _ _ (equivalence s));unfold context.
 repeat first [apply Forall_cons|apply Forall_nil];[apply standard_ticket,cl|apply(numeral_order _ b c);lia|
 apply(numeral_order _ p c);lia|apply(numeral_order _ (rk p)c);lia|apply(RankCut.Standard.power_at _ b)|
 rewrite read_name by discriminate;apply(Domain.standard _ s p cl)|
 rewrite read_name by discriminate;apply(Domain.standard _ s b cl)|exact hit]. Qed.
Lemma standard_target {n} G b(a h:term n)(cl:derives G(Virtual.closed Stopped.law))(nm:derives G(Gate.name a h)):
 derives G(read window(env(numeral b)(numeral(rk b))a h)(actual false)).
Proof.
 set(e:=env(numeral b)(numeral(rk b))a h).
 apply(Branch.cases G (read window e present)).
 - apply(ex_at window _ e 4 _ (numeral(2^b))),(ex_at window _ _ 5 _ (numeral(rk(2^b)))),conjunction_intro.
   + apply Gate.standard,under,cl.
   + apply(power_rows _ false b a h);[apply under,cl|apply here_rule].
 - eapply(supply window _ e _ _ (absent false));repeat first [apply Forall_cons|apply Forall_nil];[apply here_rule|apply under;exact nm].
Qed.
Print Assumptions standard_base.
Print Assumptions standard_target.
