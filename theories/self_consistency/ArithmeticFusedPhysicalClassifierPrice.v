(** The classifier at a reducing argument digit fits 1,451 rows. Its original
    read and the physical endpoint bound suffice independently of the body. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning ArithmeticFusedRetainedCalleeFormation ArithmeticFusedPathDeclarationHead
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedPaidCallerRead ArithmeticFusedPaidLowerRow
 ArithmeticFusedCalleeReceipt ArithmeticFusedPaidCopiedReturn ArithmeticFusedPaidFiringRead ArithmeticFusedPaidCopyBounds ArithmeticFusedPaidClassifierAgreement ArithmeticProjectedRawInput
 ArithmeticFusedMarkedCalleeHistory ArithmeticCapturedLiteralEntry ArithmeticFusedZeroHead ArithmeticFusedCompactVariableOrigin ArithmeticScopeCarrier
 ArithmeticSuperdevelopmentSubstitutionHeight ArithmeticAuxiliaryScope ArithmeticNormalHistorySyntax ArithmeticTypedSourceParallelContractum ArithmeticNeutralTraceReadback
 ArithmeticFusedMarkedOperandHistory ArithmeticParallelPassObservation ArithmeticTypedSourcePackets ArithmeticRankedLookupInterfaces ArithmeticNeutralClassifierReadback
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticExponentLaws ArithmeticSuccessorDeductions ArithmeticCapturedLowerEntry.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPhysicalDigitScope.
From PTSrk.SelfConsistency Require Import ArithmeticFusedRetainedPaidReturn.
Module ArithmeticFusedPhysicalClassifierPrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation grade:=ArithmeticRankedLookupInterfaces.grades.
Local Opaque iterate.

Theorem at_digit G Q P T S budget v r p q root s D C V0 U V ca i cb j A t B
 arg_pass class_pass x last len H index y Z original script cod old fresh terminal W R rounds L
 (M:=dst P T S)(n:=s 0)
 (base:basis G Q P T S budget v r p q root s D C)(pt:derives G(point Q P r n(s 2)(s 1)D(s 3)V0))
 (before:derives G(Eq(r 3)(pi U V)))(ranks:derives G(grade Q(r 0)(r 1)U V ca i cb j))
 (fn:derives G(Eq(s 3)(lam A t)))(visible:derives G(Eq V0(pi A B)))
 (fa:derives G(fr arg_pass))(fc:derives G(fr class_pass))
 (arg_size:derives G(Le(arg_pass 0)(iterate 650 v)))(class_budget:derives G(fee class_pass rounds v))
 (sx:sc G n x)(nz:derives G(nf M n Z))
 (loc:derives G(pos arg_pass n x last len H index y))
 (head:derives G(read Q(Succ n)original script cod))(edge:adv G n B x old fresh)
 (mr:derives G(model W R(Succ W)))(sub0:derives G(fact R(Succ W)Substitute[s 2;s 3;original;old]))
 (sub1:derives G(fact R(Succ W)Substitute[s 2;s 3;cod;terminal]))
 (walk:derives G(hist(class_pass 0)(class_pass 5)n terminal Z rounds L)):
 derives G(ArithmeticFusedCalleeReceipt.priced M(iterate 1451 v)n y B Z).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationHead.ready base). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(bd:=ArithmeticFusedPathDeclarationHead.small base). pose(space:=ArithmeticFusedPathDeclarationHead.funds base).
 pose(data0:=ArithmeticFusedRetainedCalleeFormation.at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   base pt before ranks fn visible).
 pose(cert:=and_right _ _ _ data0).
 pose(cost:=ArithmeticFusedRetainedCalleeFormation.input_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   base pt before ranks fn visible).
 pose(top:=increasing 652 G v). pose(k:=and_left _ _ _ cost). pose(nn:=and_left _ _ _ (and_right _ _ _ cost)).
 pose(ub:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cost))).
 pose(ts:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cost))).
 pose(nb:=transitive _ _ _ _ nn top).
 pose(bb:=transitive _ _ _ _ (and_right _ _ _ ts)(height_monotone 85 652 ltac:(lia)G v)).
 assert(ns:derives G(Le(Succ n)(iterate 652 v))).
 { eapply transitive;[eapply ArithmeticSuccessorDeductions.successor_monotone;exact nn|].
   eapply transitive with(t:=iterate 1 v);[apply ArithmeticExponentLaws.lower|apply height_monotone;lia]. }
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A B mm(and_left _ _ _ cert)).
 pose(bound:=ArithmeticFusedPaidCopyBounds.position G arg_pass n x last len H index y v arg_size loc).
 pose(zb:=ArithmeticFusedPaidCopyBounds.digit G(class_pass 0)L Zero Z v(and_left _ _ _ class_budget)
   (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ walk)).

 pose(so:=ArithmeticFusedRetainedPaidReturn.scope G M v n(s 3)mm(and_left _ _ _ space)nb(transitive _ _ _ _ ub top)(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(sB:=ArithmeticFusedRetainedPaidReturn.scope G M v(Succ n)B mm(and_left _ _ _ space)ns bb(and_right _ _ _ norms)).
 pose(sy:=ArithmeticFusedPhysicalDigitScope.at_price G M arg_pass n x last len H index y v mm fa sx loc nb(and_right _ _ _ bound)(and_left _ _ _ space)).
 change 1451 with (1100+351);rewrite iterate_add.
 pose(w:=iterate 351 v).
 assert(pay:derives G(Le(iterate 1264 w)(iterate 3413 v)))by(unfold w;rewrite <-iterate_add;apply height_monotone;lia).
 eapply(ArithmeticFusedPaidCopiedReturn.priced_classifier_at_cut G Q M arg_pass class_pass w n(s 2)B x old fresh last H len index y Z
   (s 3)original cod script terminal rounds L W R mq mm fa).
 - unfold ArithmeticNeutralTraceReadback.fields,w;rewrite <-iterate_add.
   repeat first[solve[eapply transitive;[field class_budget|apply height_monotone;lia]]|apply and_intro].
 - exact(transitive _ _ _ _ pay(and_left _ _ _ space)).
 - exact(transitive _ _ _ _ pay(and_right _ _ _ space)).
 - exact(transitive _ _ _ _ (and_left _ _ _ bd)(increasing 351 G v)).
 - exact(transitive _ _ _ _ (and_right _ _ _ bd)(increasing 351 G v)).
 - exact(transitive _ _ _ _ ub(increasing 351 G v)).
 - exact(transitive _ _ _ _ nn(increasing 351 G v)).
 - exact(transitive _ _ _ _ (and_right _ _ _ ts)(height_monotone 85 351 ltac:(lia)G v)).
 - unfold w;rewrite <-iterate_add;exact(transitive _ _ _ _ (and_right _ _ _ bound)(height_monotone 652 (650+351) ltac:(lia)G v)).
 - unfold w;rewrite <-iterate_add;exact zb.
 - exact so.
 - exact sx.
 - exact sy.
 - exact sB.
 - exact k.
 - exact head.
 - exact nz.
 - exact edge.
 - exact loc.
 - exact mr.
 - exact sub0.
 - exact sub1.
 - exact fc.
 - exact walk.
Qed.
End ArithmeticFusedPhysicalClassifierPrice.
Print Assumptions ArithmeticFusedPhysicalClassifierPrice.at_digit.
