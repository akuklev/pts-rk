(** Remove the binder from a physical read of a weakened term. The
    original term starts an actual counted Standard path bounded by the
    observed certificate, and its endpoint is the computed substitution
    in the physical output. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicReadPath ArithmeticFusedSymbolicReadSubstitution ArithmeticProjectedRawInput
 ArithmeticConstructedSubstitutionSyntax ArithmeticCountedModelBounds ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticFactTransport ArithmeticShiftCancellation ArithmeticGuardedSubstitutionSweep ArithmeticAtomicContractumObserver
 ArithmeticWorkerBodyAtomicSyntax ArithmeticHereditaryNormalSyntax ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticTypedSourceTransfer.
Module ArithmeticFusedResidentLoweredPath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation op B R a b:=(fact R(Succ B)Shift[Zero;a;b]).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation scoped:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation output:=ArithmeticFusedSymbolicReadPath.output. Local Abbreviation path:=ArithmeticFusedSymbolicReadPath.path.
Local Abbreviation pack:=ArithmeticConstructedSubstitutionSyntax.package. Local Abbreviation point:=ArithmeticConstructedSubstitutionSyntax.point.
Local Abbreviation mod B R:=(model B R(Succ B)). Local Abbreviation sub:=ArithmeticCountedModelBounds.sub.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma point_path G C n U t dest d old i D T R N H S a b mass W Q Z
 (bound:derives G(Le i d))(p:derives G(point C n Zero U U Zero t i dest D T R N H S a b mass))
 (mq:derives G(mod W Q))(shift:derives G(op W Q old t))(go:output G n U t dest d old Z):derives G Z.
Proof.
 assert(md:derives G(mod(sub C)D))by field p.
 assert(before:derives G(raw(sub C)D t U a))by field p.
 pose(cancel:=ArithmeticShiftCancellation.cross_model G W Q(sub C)D Zero U old t a mq md shift before).
 assert(start:derives G(raw(sub C)D t U old))by(eapply ArithmeticFactTransport.transport;[|exact before];eqs).
 exact(ArithmeticFusedSymbolicReadPath.from_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sub C)D _ bound p md start go).
Qed.
Lemma at_package G C n U t dest d old i W R Z (bound:derives G(Le i d))(p:derives G(pack C n Zero U U Zero t i dest))
 (mr:derives G(mod W R))(shift:derives G(op W R old t))(go:output G n U t dest d old Z):derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact p];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 9 G(ArithmeticConstructedSubstitutionSyntax.storage C)F);pose(data:=here L F)end.
 eapply point_path;[exact(m _ bound)|exact data|lift m mr model_rename|lift m shift fact_rename|exact(ArithmeticFusedSymbolicReadPath.carry _ _ _ _ _ _ _ _ _ _ m go)].
Qed.
Theorem from_read G P n U old t dest d W R Z (mm:derives G(conditions P))(r:derives G(read P(Succ n)t d dest))
 (su:scoped G n U)(mr:derives G(mod W R))(shift:derives G(op W R old t))(go:output G n U t dest d old Z):derives G Z.
Proof.
 eapply(ArithmeticFusedSymbolicReadSubstitution.from_read G P n U t d dest Z mm r su).
 intros J g C i m bound p.
 eapply at_package;[exact bound|exact p|lift m mr model_rename|lift m shift fact_rename|exact(ArithmeticFusedSymbolicReadPath.carry _ _ _ _ _ _ _ _ _ _ m go)].
Qed.
End ArithmeticFusedResidentLoweredPath.
Print Assumptions ArithmeticFusedResidentLoweredPath.from_read.
