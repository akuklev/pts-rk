From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Uniform Require Language.
From RankSep Require Domain Edges Logic Original Sentences Singleton.
From RankMeet Require Source Endpoint Induction Stress Pattern Support Diagnostic.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Example literal_source:Source.claim=H.All(H.All(H.Ex(H.All(H.Iff
 (Theories.mem(H.Var 0)(H.Var 1))
 (H.And(Theories.mem(H.Var 0)(H.Var 2))(Theories.mem(H.Var 0)(H.Var 3))))))).
Proof. reflexivity. Qed.
Example translation:derives [] (implication
 (Logic.read Edges.window Uniform.Language.empty (RankMeet.Sentence.quant(Logic.meet Induction.course RankMeet.Least.deletion)))
 (RankSep.Sentences.sentence true Source.claim)).
Proof. exact Induction.decision. Qed.
Example specimen {n} G (cl:@derives n G(ModelChoice.Virtual.closed ClosedCut.Stopped.law)):
 derives G(Logic.read Edges.window (Original.put(Stress.base_env 13 14)12)
 (Logic.meet(Domain.named true 4 5)(Domain.forall_name true 6 7(Logic.iffH
 (Domain.member 6 7 4 5)(Logic.andH(Domain.member 6 7 2 3)(Domain.member 6 7 0 1)))))).
Proof. exact(Stress.ground G 13 14 cl). Qed.
Example selected_bits:PeanoNat.Nat.testbit 12 0=false /\ PeanoNat.Nat.testbit 12 1=false /\
 PeanoNat.Nat.testbit 12 2=true /\ PeanoNat.Nat.testbit 12 3=true.
Proof. repeat split;reflexivity. Qed.
Example open_parameters {n} G (e:nat->term n) m
 (a:derives G(Domain.name true(e 2)(e 3)))(b:derives G(Domain.name true(e 0)(e 1)))
 (limit:derives G(universal(implication
 (conjunction(HierarchyTest.Graphs.bit(variable fzero)(trename fsucc(e 2)))
 (HierarchyTest.Graphs.bit(variable fzero)(trename fsucc(e 0))))
 (less_equal(variable fzero)(numeral m))))):
 derives G(Logic.read Edges.window e (Logic.ex 4(Logic.ex 5(Logic.meet(Domain.named true 4 5)Endpoint.rows)))).
Proof. exact(Support.construct G e m a b limit). Qed.
Example high_indices k:
 AppendixA.FiniteCodes.member (S(S k))(Stress.operand k 0) /\
 AppendixA.FiniteCodes.member (S(S(S k)))(Stress.operand k 1) /\
 AppendixA.FiniteCodes.member 0(Stress.operand k 0) /\ ~AppendixA.FiniteCodes.member 0(Stress.operand k 1) /\
 AppendixA.FiniteCodes.member 1(Stress.operand k 1) /\ ~AppendixA.FiniteCodes.member 1(Stress.operand k 0).
Proof. split;[apply Stress.high_member|split;[apply Stress.high_member|apply Stress.private_bit]]. Qed.
Print Assumptions literal_source.
Print Assumptions translation.
Print Assumptions specimen.
Print Assumptions selected_bits.
Print Assumptions open_parameters.
Print Assumptions high_indices.
From RankMeet Require Readback.
Example every_digit {n} G (e:nat->term n)
 (facts:Forall (fun t=>derives G(Logic.read Edges.window e t)) RankMeet.Readback.inputs):
 derives G(universal(conjunction
 (implication(HierarchyTest.Graphs.bit(variable fzero)(trename fsucc(e 4)))
 (conjunction(HierarchyTest.Graphs.bit(variable fzero)(trename fsucc(e 2)))
 (HierarchyTest.Graphs.bit(variable fzero)(trename fsucc(e 0)))))
 (implication(conjunction(HierarchyTest.Graphs.bit(variable fzero)(trename fsucc(e 2)))
 (HierarchyTest.Graphs.bit(variable fzero)(trename fsucc(e 0))))
 (HierarchyTest.Graphs.bit(variable fzero)(trename fsucc(e 4)))))).
Proof. exact(RankSep.Rules.supply Edges.window _ e G _ RankMeet.Readback.exact facts). Qed.
Print Assumptions every_digit.
