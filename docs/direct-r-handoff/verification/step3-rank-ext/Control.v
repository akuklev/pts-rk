From Stdlib Require Import Lists.List Lia Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode.
From HierarchyTest Require Graphs Readback.
From ClosedCut Require Stopped.
From ModelChoice Require Virtual.
From RankExt Require Sentences Gate Bits Difference Endpoint.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Definition ext:=Theories.extensionality_formula(H.Var 0)(H.Var 1).
Definition hv:=Theories.hierarchy_formula(H.Var 0)(H.Var 1).
Definition close p:=H.All(H.All p).
Definition lines:=[Hilbert.Line ext(Hilbert.Ax(Theories.HExt(H.Var 0)(H.Var 1)));
 Hilbert.Line(H.All ext)(Hilbert.Gen 0);Hilbert.Line(close ext)(Hilbert.Gen 1)].
Theorem literal : Theories.check_proof Theories.TH lines(close ext)=true /\
 ProofCode.check_code_for Theories.TH(close ext)(ProofCode.encode_packet_code
 (ProofCode.Packet Theories.TH(close ext)lines))=true /\
 derives [] (conjunction(Sentences.sentence(close ext))(Sentences.sentence(close hv))) /\
 derives [] (conjunction(Sentences.mixed(close ext))(Sentences.mixed(close hv))).
Proof. split;[reflexivity|split;[rewrite ProofCode.check_code_encode;reflexivity|]].
 split;apply conjunction_intro;[exact(Sentences.arbitrary false)|exact(Sentences.arbitrary true)|
 exact(Sentences.realized false)|exact(Sentences.realized true)]. Qed.
Theorem wrong_reference : Theories.check_proof Theories.TH
 [Hilbert.Line ext(Hilbert.Ax(Theories.HExt(H.Var 0)(H.Var 1)));
 Hilbert.Line(H.All ext)(Hilbert.Gen 0);Hilbert.Line(close ext)(Hilbert.Gen 0)](close ext)=false.
Proof. reflexivity. Qed.
Theorem standard_pair : Nat.log2 4=Nat.log2 5 /\ Readback.rank 4=Readback.rank 5 /\
 forall n G (cl:@derives n G(Virtual.closed Stopped.law)),
 derives G(Gate.name(numeral 4)(numeral(Readback.rank 4))) /\
 derives G(Gate.name(numeral 5)(numeral(Readback.rank 5))) /\
 derives G(Gate.name zero(numeral(Readback.rank 0))) /\
 derives G(neg(Graphs.member zero(numeral(Readback.rank 0))(numeral 4)(numeral(Readback.rank 4)))) /\
 derives G(Graphs.member zero(numeral(Readback.rank 0))(numeral 5)(numeral(Readback.rank 5))).
Proof. split;[reflexivity|split;[reflexivity|intros]]. repeat split;
 [apply Gate.standard,cl|apply Gate.standard,cl|exact(Gate.standard G 0 cl)|
 exact(Bits.absent_edge G 0 4 ltac:(discriminate))|exact(Bits.present_edge G 0 5 eq_refl)]. Qed.
Theorem independent {n} G (v:nat->term n)
 (a:derives G(Gate.name(v 2)(v 3)))(b:derives G(Gate.name(v 0)(v 1)))
 (ne:derives G(neg(equal(v 2)(v 0)))):derives G(Restriction.read v Difference.witness).
Proof.
 pose proof(Difference.distinguish n v)as d.
 eapply implication_elim;[|exact ne]. eapply implication_elim;[|exact a]. eapply implication_elim;[|exact b].
 apply weakening with(Γ:=[]);[apply implication_intro,implication_intro,implication_intro;exact d|intros p []].
Qed.
Print Assumptions literal.
Print Assumptions wrong_reference.
Print Assumptions standard_pair.
Print Assumptions independent.
