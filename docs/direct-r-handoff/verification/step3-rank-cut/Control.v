From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From RankCountermodel Require Split Cofinal Eventual Certificate Endpoint.
From Uniform Require Language.
From HierarchyTest Require Readback.
From ModelChoice Require Virtual.
From ClosedCut Require Stopped.
From RankCut Require Arithmetic Standard Names Objects Hierarchy Endpoint.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Definition hv:=Theories.hierarchy_formula(H.Var 0)(H.Var 1).
Definition closed_hv:=H.All(H.All hv).
Definition lines:=[Hilbert.Line hv(Hilbert.Ax(Theories.HV(H.Var 0)(H.Var 1)));
 Hilbert.Line(H.All hv)(Hilbert.Gen 0); Hilbert.Line closed_hv(Hilbert.Gen 1)].
Theorem source_and_target : Theories.check_proof Theories.TH lines closed_hv=true /\
 ProofCode.check_code_for Theories.TH closed_hv
 (ProofCode.encode_packet_code(ProofCode.Packet Theories.TH closed_hv lines))=true /\
 derives [] (Hierarchy.sentence closed_hv).
Proof. split;[reflexivity|split;[rewrite ProofCode.check_code_encode;reflexivity|exact Hierarchy.hierarchy]]. Qed.
Theorem same_split : Eventual.dne -> forall threshold,exists N, threshold<N /\
 Split.sat N Split.origin RankCut.Endpoint.selected /\ ~Split.sat N Split.origin Certificate.translated.
Proof. intros dne threshold. destruct(Eventual.soundness _ _ RankCut.Endpoint.realized)as[k all].
 set(i:=Nat.max k threshold). exists(Cofinal.code i). pose proof(proj1(Cofinal.past i))as past.
 split;[unfold i in *;lia|]. split;[apply all;[unfold i in *;lia|exact dne|intros B empty;inversion empty]|
 apply RankCountermodel.Endpoint.fails]. Qed.
Theorem unbounded_standard k : @derives 0 [] (implication(Virtual.closed Stopped.law)
 (Arithmetic.name(numeral k)(numeral(Readback.rank k)))).
Proof. apply implication_intro,RankCut.Standard.admitted,hypothesis;now left. Qed.
Print Assumptions source_and_target.
Print Assumptions same_split.
Print Assumptions unbounded_standard.
