(** A copied application with a literal lambda head needs at least one
    physical sweep to reach its observed normal endpoint. The same original
    clock can therefore select both proper children without a positivity guard. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticGuardedArgumentEndpoint ArithmeticCapturedArgumentEndpoint
 ArithmeticNormalHistoryTraversal ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticSubstitutionCrossModel
 ArithmeticGuardedSubstitutionSweep ArithmeticTypedSourceParallelContractum ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile
 ArithmeticFusedZeroHead ArithmeticNormalInversion ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedCopiedFiringClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam).

Lemma zero G q n t U L len F W R y (fq:derives G(frame q))(mr:derives G(model W R(Succ W)))(sub:derives G(raw W R t U y))
 (seen:derives G(next q n t U L len F))(eq0:derives G(Eq len Zero)):derives G(Eq y F).
Proof.
 eapply (ArithmeticGuardedArgumentEndpoint.open_next G q n t U L len F _ seen);intros J f init m data.
 pose(q1:=ren f q). pose (fq1:=ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename):derives J(frame q1)).
 pose (first:=ArithmeticSubstitutionCrossModel.unique J (rn f W)(rn f R)(q1 2)(q1 1)Zero(rn f U)(rn f t)(rn f y)init
   ltac:(lift m mr model_rename)(and_left _ _ _ fq1)ltac:(lift m sub ArithmeticGuardedSubstitutionSweep.raw_ren)
   (and_left _ _ _ (and_right _ _ _ data))).
 eapply transitivity;[exact first|].
 eapply (ArithmeticCapturedArgumentEndpoint.open_path J q1 (rn f n)init(rn f F)(rn f len)_ (and_right _ _ _ (and_right _ _ _ data))).
 intros K g word more history.
 exact (ArithmeticNormalHistoryTraversal.finish K (rn g(q1 0))word(rn g(rn f len))(rn g init)(rn g(rn f F))
   (more _ (m _ eq0))(ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ history)(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ history)).
Qed.

Theorem predecessor G P q n t U L len F W R y A body x
 (mp:derives G(conditions P))(fq:derives G(frame q))(mr:derives G(model W R(Succ W)))(sub:derives G(raw W R t U y))
 (image:derives G(Eq y(app(lam A body)x)))(seen:derives G(next q n t U L len F))(normal:derives G(nf P n F)):
 derives G(BEx len(Eq(shift_term len)(Succ(Var 0)))).
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G len)| |apply here].
 match goal with |-derives (?H::?D) _=>pose (J:=H::D);pose (m:=fun Z (v:derives G Z)=>under G H Z v) end.
 pose (same:=zero J q n t U L len F W R y (m _ fq)(m _ mr)(m _ sub)(m _ seen)(here _ _)).
 pose (lit:=transitivity _ _ _ _ (symmetry _ _ _ same)(m _ image)).
 assert (bad:derives J(nf P n(app(lam A body)x))).
 { eapply ArithmeticFactTransport.transport;[|exact (m _ normal)];exact (eq_reflexivity _ _,(lit,tt)). }
 pose (head:=and_left _ _ _ (ArithmeticFusedZeroHead.children J P ArithmeticBinaryConstructors.AppNode n(lam A body)x(m _ mp)bad)).
 apply false_elim;exact (ArithmeticNormalInversion.atomic_no_lambda J _ _ _ _ _ n A body (normal_model _ _ (m _ mp))head).
Qed.
End ArithmeticFusedCopiedFiringClock.
Print Assumptions ArithmeticFusedCopiedFiringClock.predecessor.
