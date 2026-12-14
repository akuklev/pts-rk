(** When the body selects binder zero, its completed subject and classifier
    reads return the operand and its actual type in the original lower row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView ArithmeticFusedRetainedCalleeFormation ArithmeticDevelopedRegisteredOperator
 ArithmeticDevelopedPhysicalCallerGrades ArithmeticDevelopedReturnedProductGrades ArithmeticDevelopedReturnedBinderGrades ArithmeticDevelopedReturnedBinderOrigin
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite ArithmeticRankedRedexProgram
 ArithmeticSelectedStampWitness ArithmeticRankedRedexCases ArithmeticSelectedLambdaComparison ArithmeticFusedOccurrenceCopyInterface ArithmeticBinaryConstructors
 ArithmeticRankStampWitness ArithmeticUniformRankedNodes ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticFusedReturnGradeInduction ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedCompactVariableOrigin
 ArithmeticTypingFunctionality ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSelectedTypedMarkTable ArithmeticDevelopedSelectedBody ArithmeticParallelPassBounds ArithmeticRankedOccurrenceInduction ArithmeticUniformStampObservers.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead
 ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticStampCopySupply ArithmeticSelectedSubstitutionLeaves
 ArithmeticCheckerFacts ArithmeticDevelopedNormalDigit ArithmeticTypedSourcePackets ArithmeticHereditaryNormalSyntax
 ArithmeticOccurrenceRouteAlternatives ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticNeutralClassifierReadback.
Module ArithmeticDevelopedSelectedOperandIdentity.
Import ArithmeticCheckerFacts.ArithmeticCheckerFacts ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation call_rule:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row. Local Abbreviation past:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].


Local Abbreviation var:=(unary TVar).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation box:=ArithmeticOccurrenceCopyCarrier.fields.


Definition at_number G W R K s t x h y script c
 (mr:derives G(model W R(Succ W)))(mk:derives G(conditions K))(number:derives G(fact R(Succ W)Natural[c;Zero]))
 (old:derives G(Eq t(var c)))(entry:derives G(lower K s t x h y script))(result:derives G(ty K(s 0)(s 1)(s 5)(s 6))):
 derives G(And(Eq(s 5)(s 2))(Eq(s 6)(s 3))).
Proof.
 assert(subject:derives G(ArithmeticNeutralClassifierReadback.pair(syntax_bound K)(syntax_table K)(normal_bound K)(normal_table K)
 (s 0)(s 2)t(s 5)x h))by field entry.
 assert(run:derives G(fact(syntax_table K)(Succ(syntax_bound K))Substitute[Zero;s 2;var c;x])).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ subject)];eqs. }
 pose(value:=ArithmeticSelectedSubstitutionLeaves.selected_cross G W R(syntax_bound K)(syntax_table K)c(s 2)x mr(original_model _ _ mk)number run).
 assert(r0:derives G(read K(s 0)(s 2)h(s 5))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ subject)];eqs. }
 pose(arg:=and_left _ _ _ entry).
 pose(eq0:=symmetry _ _ _ (ArithmeticDevelopedNormalDigit.identity G K K(s 0)(s 2)h(s 5)mk mk(and_right _ _ _ arg)r0)).
 assert(out:derives G(ty K(s 0)(s 1)(s 2)(s 6))).
 { eapply ArithmeticFactTransport.transport;[|exact result];eqs. }
 apply and_intro;[exact eq0|].
 eapply ArithmeticTypingFunctionality.type_unique;[exact(original_model _ _ mk)|exact(normal_model _ _ mk)|exact out|exact(and_left _ _ _ arg)].
Qed.

Definition selected G q K s t x h y script
 (mr:derives G(model(q 0)(q 1)(Succ(q 0))))(mk:derives G(conditions K))
 (choice:derives G(picked q Zero t))(entry:derives G(lower K s t x h y script))(result:derives G(ty K(s 0)(s 1)(s 5)(s 6))):
 derives G(And(Eq(s 5)(s 2))(Eq(s 6)(s 3))).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true q Zero t Zero Zero Zero);[exact choice|].
 intros J f a mv _ chosen;cbn [rename_formula].
 eapply(at_number J(rn f(q 0))(rn f(q 1))(rename_parameters f K)(ArithmeticParallelPassBounds.acted f s)
 (rn f t)(rn f x)(rn f h)(rn f y)(rn f script)(a 0));[lift mv mr model_rename|lift mv mk conditions_rename|
 exact(and_right _ _ _ chosen)|exact(and_left _ _ _ chosen)|lift mv entry ArithmeticCapturedLowerEntry.row_ren|lift mv result ArithmeticTypedEnvironmentSyntax.typing_rename].
Qed.

Theorem at_firing G p s r d old F Copy label flag B u K n D z A C returned V ca i cb j x h y script
 (mk:derives G(conditions K))(fr:frame G p old s d r F)(cp:derives G(cert(worker p s r d)Copy label flag))
 (body0:derives G(Not(shape true(r 3))))(out:derives G(Eq(r 9)(lam B u)))
 (entry:derives G(lower K(slots n D z A C returned V ca i cb j)(r 3)x h y script))
 (end_ty:derives G(ty K n D returned V)):
 derives G(And(Eq(r 9)(r 6))(And(Eq label(r 7))(And(Eq returned z)(Eq V A)))).
Proof.
 pose(q:=box(r 0)(r 1)(ArithmeticStampCopySupply.copy_cap(worker p s r d))Copy).
 pose(mr:=ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ fr).
 assert(machine:derives G(ArithmeticOccurrenceCopyDescent.models q))by(apply and_intro;[exact mr|exact(and_left _ _ _ cp)]).
 assert(move:derives G(ArithmeticOccurrenceCopyDescent.move q Zero(r 6)(r 7)(r 3)(r 11)(r 9)label)).
 { apply and_intro;[exact(ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ fr)|exact(and_left _ _ _ (and_right _ _ _ cp))]. }
 pose(cases0:=ArithmeticFusedOccurrenceCopyChoice.at_binary G true q Zero(r 6)(r 7)(r 3)(r 11)(r 9)label B u machine move out).
 eapply or_elim;[exact cases0|apply false_elim;eapply imp_elim;[apply under;exact body0|apply here]|].
 match goal with |-derives (?H::?L) _=>pose(side:=here L H)end.
 pose(equal:=and_right _ _ _ (and_right _ _ _ side)).
 apply and_intro;[exact(and_left _ _ _ equal)|apply and_intro;[exact(and_right _ _ _ equal)|]].
 eapply(selected _ q K(slots n D z A C returned V ca i cb j)(r 3)x h y script);[apply under;exact mr|apply under;exact mk|
 exact(and_left _ _ _ side)|apply under;exact entry|apply under;exact end_ty].
Qed.
End ArithmeticDevelopedSelectedOperandIdentity.
Print Assumptions ArithmeticDevelopedSelectedOperandIdentity.at_firing.
