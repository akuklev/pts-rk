From Stdlib Require Import Lists.List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From Robinson Require Import FiniteFold.
From ClosedCut Require Stopped.
From ModelChoice Require Virtual.
From HierarchyTest Require Readback Graphs.
From RankExt Require Gate Bits.
From RankSep Require Sentences Edges Original Singleton Rules Filter Domain Exact Candidate.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Definition base:=H.Var 0.
Definition test:=H.Eq(H.Var 0)(H.Var 2).
Definition law:=H.Ex(H.All(H.Iff(Theories.mem(H.Var 0)(H.Var 1))
 (H.And(Theories.mem(H.Var 0)(H.Var 2))(H.Eq(H.Var 0)(H.Var 3))))).
Definition close p:=H.All(H.All p).
Definition cert:=[Hilbert.Line law(Hilbert.Ax(Theories.HSep base test));Hilbert.Line(H.All law)(Hilbert.Gen 0);
 Hilbert.Line(close law)(Hilbert.Gen 1)].
Theorem source:
 Theories.check_proof Theories.THFinite cert(close law)=true /\
 ProofCode.check_code_for Theories.THFinite(close law)(ProofCode.encode_packet_code(ProofCode.Packet Theories.THFinite(close law)cert))=true /\
 derives [](Sentences.mixed(close law)).
Proof. split;[reflexivity|split;[rewrite ProofCode.check_code_encode;reflexivity|exact(conjunction_left _ _ _ _ Sentences.joint)]]. Qed.
Theorem shifted_parameter:
 Theories.check_proof Theories.THFinite
 [Hilbert.Line law(Hilbert.Ax(Theories.HSep base(H.Eq(H.Var 0)(H.Var 1))));Hilbert.Line(H.All law)(Hilbert.Gen 0);
 Hilbert.Line(close law)(Hilbert.Gen 1)](close law)=false.
Proof. reflexivity. Qed.
Theorem same_domain:derives [](conjunction(Sentences.sentence true(close law))
 (conjunction(Sentences.sentence true(close(Theories.extensionality_formula(H.Var 0)(H.Var 1))))
 (Sentences.sentence true(close(Theories.hierarchy_formula(H.Var 0)(H.Var 1)))))).
Proof. apply conjunction_intro;[apply Sentences.separation|apply conjunction_intro;[apply(Sentences.previous false)|apply(Sentences.previous true)]]. Qed.
Definition case_env {n} b:=@Original.env n(numeral b)(numeral(Readback.rank b))(numeral 5)(numeral(Readback.rank 5)).
Theorem different_outputs {n} G (cl:@derives n G(Virtual.closed Stopped.law)):
 derives G(RankSep.Logic.read Edges.window(Original.put(case_env 2)4)(Singleton.rows true)) /\
 derives G(RankSep.Logic.read Edges.window(Original.put(case_env 1)0)(Singleton.rows true)) /\
 derives G(neg(equal(numeral 4)(numeral 5))).
Proof. split.
 - exact(Original.power_rows G true 2 (numeral 5)(numeral(Readback.rank 5))cl(Bits.present_edge G 2 5 eq_refl)).
 - split;[|apply theory,ax_neq;lia].
   apply(RankSep.Rules.supply _ _ _ _ _ (Singleton.empty_rows true));apply Forall_cons;[|apply Forall_cons;[apply(Bits.absent_edge G 1 5);discriminate|constructor]].
   apply implication_intro;eapply implication_elim;[eapply implication_elim;[apply here_rule|apply equality_refl]|apply equality_refl].
Qed.
Theorem previous_target {n} G (b:nat)(a h:term n)(cl:derives G(Virtual.closed Stopped.law))(nm:derives G(Gate.name a h)):
 derives G(RankSep.Logic.read Edges.window(Original.env(numeral b)(numeral(Readback.rank b))a h)(Singleton.goal false)).
Proof. eapply(RankSep.Rules.supply _ _ _ _ _ (Singleton.literal false));constructor;[exact(Original.standard_target G b a h cl nm)|constructor]. Qed.
Theorem original_candidate {n} G (i r a h:term n)(observer:derives G(Gate.name i r))(base_name:derives G(Gate.name a h))
 (included:derives G(Graphs.member i r a h)):
 derives G(existential(conjunction(less_equal(variable fzero)(trename fsucc a))
 (RankCut.Arithmetic.power(trename fsucc i)(variable fzero)))).
Proof. eapply(RankSep.Rules.supply Edges.window _ (Original.env i r a h) G _ Candidate.bounded_power).
 repeat first[apply Forall_cons|apply Forall_nil];assumption. Qed.
Print Assumptions original_candidate.
Print Assumptions source.
Print Assumptions shifted_parameter.
Print Assumptions same_domain.
Print Assumptions different_outputs.
Print Assumptions previous_target.
