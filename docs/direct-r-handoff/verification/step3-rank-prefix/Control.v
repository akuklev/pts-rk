From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories ProofCode.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ClosedCut Require Stopped.
From ModelChoice Require Virtual.
From RankSep Require Import Rules Mask Edges Domain Filter Singleton.
From RankMeet Require Import Rows Least Stress.
From RankMinimum Require Recovery Restriction.
From RankPrefix Require Bank Division SearchBank Reader Policy Patterns Family Collect Quantified Sentences Bounded Escape TopGeometry Chain Unbounded.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Example literal :
 Quantified.claim=H.All(H.All(H.Ex(H.All(H.Iff(Theories.mem(H.Var 0)(H.Var 1))
 (H.And(Theories.mem(H.Var 0)(H.Var 2))
 (H.Ex(H.And(Theories.mem(H.Var 0)(H.Var 1))(Theories.mem(H.Var 0)(H.Var 4))))))))).
Proof. reflexivity. Qed.
Example five_laws:derives [] (conjunction(RankPrefix.Sentences.mixed Quantified.claim)
 (conjunction(RankPrefix.Sentences.mixed RankMeet.Source.claim)
 (conjunction(RankPrefix.Sentences.mixed SeparationTest.Source.claim)
 (conjunction(RankPrefix.Sentences.mixed(RankExt.Sentences.claim false))
 (RankPrefix.Sentences.mixed(RankExt.Sentences.claim true)))))).
Proof. exact Quantified.joint. Qed.
Example original_checker:ProofCode.check_code_for Theories.THFinite Quantified.claim
 (ProofCode.encode_packet_code(ProofCode.Packet Theories.THFinite Quantified.claim Quantified.lines))=true.
Proof. exact(proj2(Quantified.checked _ (or_intror eq_refl))). Qed.
Example old_table {n} G (e:nat->term n) i t k (cert:derives G(fm e Restriction.certificate))
 (inside:derives G(less_equal i(e 0)))(arg:derives G(Uniform.Selector.good t))
 (on:derives G(HierarchyTest.Graphs.bit i t))(std:derives G(less_equal i(numeral k))):
 derives G(fm(set(set e 0 i)16 t)Recovery.fixed).
Proof. exact(Reader.bounded_query G e i t k cert inside arg on std). Qed.
Example raw_meet:seq(Bank.condition Bank.palette)[named true 2 3]
 (witness 4(V 2)(all 6(meet(imp(digit 6 4)(meet(digit 6 2)(digit 6 0)))
 (imp(meet(digit 6 2)(digit 6 0))(digit 6 4))))).
Proof. exact Collect.raw. Qed.
Example library_order:Bank.palette=Family.menu[Patterns.membership;Patterns.overlap].
Proof. reflexivity. Qed.
Example many_filters ps p (key:In p ps):seq(Bank.condition(map Policy.clause ps))[named true 2 3]
 (witness 4(V 2)(ex 5(meet(named true 4 5)(all 6
  (meet(imp(digit 6 4)(meet(digit 6 2)(Policy.syntax p 6 0)))
       (imp(meet(digit 6 2)(Policy.syntax p 6 0))(digit 6 4))))))).
Proof. exact(Family.install ps p key). Qed.
Example impossible_min {n} G (a b t:term n):derives G(neg(SearchBank.minimum bot a b t)).
Proof. apply implication_intro;eapply existential_elim;[apply here_rule|].
 cbn [frename];exact(conjunction_left _ _ _ _ (conjunction_right _ _ _ _ (here_rule _ _))). Qed.
Example no_standard_support {n} G k (cl:@derives n G(Virtual.closed Stopped.law)):
 derives G(conjunction(Bank.name Bank.palette(numeral(Stress.operand k 0))(numeral(HierarchyTest.Readback.rank(Stress.operand k 0))))
 (conjunction(Bank.name Bank.palette(numeral(Stress.operand k 1))(numeral(HierarchyTest.Readback.rank(Stress.operand k 1))))
 (neg(RankMeet.Support.bounded_support(Stress.base_env(Stress.operand k 0)(Stress.operand k 1))k)))).
Proof. apply conjunction_intro;[apply Bank.standard,cl|apply conjunction_intro;[apply Bank.standard,cl|apply Stress.exceeds]]. Qed.
Definition two_levels:=Bounded.every(Bounded.level(Bounded.slot 0))
 (Bounded.every(Bounded.slot 0)(Bounded.denies(Bounded.same(Bounded.slot 0)(Bounded.slot 2)))).
Example nested_literal:Bounded.formula_of two_levels=
 H.All(H.Imp(Theories.mem(H.Var 0)(Theories.vh(H.Var 1)))
 (H.All(H.Imp(Theories.mem(H.Var 0)(H.Var 1))(H.Not(H.Eq(H.Var 0)(H.Var 2)))))).
Proof. reflexivity. Qed.
Example menus_agree {n} G ps qs (e:nat->term n) r f p (low:Bounded.below r f)
 (a:Bounded.named G ps e r)(b:Bounded.named G qs e r):
 derives G(iff(Bounded.reading ps e f r p)(Bounded.reading qs e f r p)).
Proof. apply conjunction_intro;apply implication_intro;
 [apply(Bounded.transfer p _ ps qs e f r low (Bounded.weaken_named _ _ _ _ a _)(Bounded.weaken_named _ _ _ _ b _))|
 apply(Bounded.transfer p _ qs ps e f r low (Bounded.weaken_named _ _ _ _ b _)(Bounded.weaken_named _ _ _ _ a _))];apply here_rule. Qed.
Example unrestricted k y z:
 let b:=AppendixA.FiniteCodes.tower(S(S k)) in
 Escape.witness(S(S k)) b y ->Escape.witness(S(S(S k))) b z->
 AppendixA.FiniteModel.val(S(S k))y<>AppendixA.FiniteModel.val(S(S(S k)))z.
Proof. exact(Escape.different_witnesses k y z). Qed.
Print Assumptions literal.
Print Assumptions five_laws.
Print Assumptions original_checker.
Print Assumptions old_table.
Print Assumptions raw_meet.
Print Assumptions library_order.
Print Assumptions many_filters.
Print Assumptions impossible_min.
Print Assumptions no_standard_support.
Print Assumptions nested_literal.
Print Assumptions menus_agree.
Print Assumptions unrestricted.

Definition chain_pred:=H.Ex(H.And(Theories.mem(H.Var 1)(H.Var 0))
 (H.Ex(Theories.mem(H.Var 1)(H.Var 0)))).
Example exact_unbounded:derives [] (RankPrefix.Sentences.mixed(H.All
 (Theories.separation_formula(H.Var 0)chain_pred))).
Proof. exact Unbounded.mixed. Qed.
Example same_nonabsolute_formula:
 Unbounded.claim=H.All Escape.law /\
 Theories.check_proof Theories.TH Unbounded.lines(H.All Escape.law)=true.
Proof. split;[reflexivity|exact(proj1(Unbounded.checked _ (or_introl eq_refl)))]. Qed.
Example last_level:
 seq (Bank.condition Bank.palette)[TopGeometry.available;no Chain.top;named true 0 1]
 (ex 2(ex 3(meet(named true 2 3)(forall_name true 4 5
 (iffH(member 4 5 2 3)(andH(member 4 5 0 1)Chain.sees)))))).
Proof. exact Unbounded.maximal. Qed.
Print Assumptions exact_unbounded.
Print Assumptions same_nonabsolute_formula.
Print Assumptions last_level.
