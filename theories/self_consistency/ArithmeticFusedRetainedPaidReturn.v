(** Pay for the body and classifier of the lambda at a retained physical
    point. Its independent caller read uses the path cutoff; the lambda's
    body and dependent codomain use their own binder at zero. *)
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
Module ArithmeticFusedRetainedPaidReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation grade:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation certified:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation receipt P:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Opaque iterate.

Lemma scope G M v n t (mm:derives G(conditions M))(bs:derives G(Le(iterate 3413 v)(syntax_bound M)))
 (nn:derives G(Le n(iterate 652 v)))(tt0:derives G(Le t(iterate 652 v)))(normal:derives G(nf M n t)):sc G n t.
Proof.
 exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|].
 eapply(ArithmeticAuxiliaryScope.normal_scope G true _ _ _ _ _ _ n t(reflexive _ _)
    (original_model _ _ mm)(original_model _ _ mm)(normal_model _ _ mm)normal).
 eapply(ArithmeticScopeCarrier.head_bound G(iterate 652 v));[|exact nn|exact tt0].
 eapply transitive;[apply ArithmeticSuperdevelopmentSubstitutionHeight.scope|].
 rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|exact bs].
Defined.

Definition returned M n D y A t B F Z ca i cb j:=And(certified M n D A t B ca i cb j)
 (And(receipt M n y t F)(receipt M n y B Z)).
Definition priced_return M v n D y A t B F Z ca i cb j:=
 And(And(Le y(iterate 652 v))(And(Le A v)(Le j v)))
 (And(certified M n D A t B ca i cb j)
 (And(ArithmeticFusedCalleeReceipt.priced M(iterate 1752 v)n y t F)
     (ArithmeticFusedCalleeReceipt.priced M(iterate 1752 v)n y B Z))).
Theorem physical_at_product G Q P T S budget v r p q root s D C V0 U V ca i cb j A t B
 body_pass arg_pass class_pass x last len H index y F Z word steps whole original script cod old fresh terminal W R rounds L
 (M:=dst P T S)(n:=s 0)
 (base:basis G Q P T S budget v r p q root s D C)(pt:derives G(point Q P r n(s 2)(s 1)D(s 3)V0))
 (before:derives G(Eq(r 3)(pi U V)))(ranks:derives G(grade Q(r 0)(r 1)U V ca i cb j))
 (fn:derives G(Eq(s 3)(lam A t)))(visible:derives G(Eq V0(pi A B)))
 (fb:derives G(fr body_pass))(fa:derives G(fr arg_pass))(fc:derives G(fr class_pass))
 (body_budget:derives G(fee body_pass whole v))(arg_size:derives G(Le(arg_pass 0)(iterate 650 v)))(class_budget:derives G(fee class_pass rounds v))
 (sx:sc G n x)(nfF:derives G(nf M n F))(nz:derives G(nf M n Z))
 (run:derives G(next body_pass n t x word steps F))(loc:derives G(pos arg_pass n x last len H index y))
 (head:derives G(read Q(Succ n)original script cod))(edge:adv G n B x old fresh)
 (mr:derives G(model W R(Succ W)))(sub0:derives G(fact R(Succ W)Substitute[s 2;s 3;original;old]))
 (sub1:derives G(fact R(Succ W)Substitute[s 2;s 3;cod;terminal]))
 (walk:derives G(hist(class_pass 0)(class_pass 5)n terminal Z rounds L)):
 derives G(priced_return M v n D y A t B F Z ca i cb j).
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
 pose(nb:=transitive _ _ _ _ nn top). pose(tb:=transitive _ _ _ _ (and_left _ _ _ ts)top).
 pose(bb:=transitive _ _ _ _ (and_right _ _ _ ts)(height_monotone 85 652 ltac:(lia)G v)).
 pose(v0:=iterate 652 v).
 assert(ns:derives G(Le(Succ n)v0)).
 { eapply transitive;[eapply ArithmeticSuccessorDeductions.successor_monotone;exact nn|].
   eapply transitive with(t:=iterate 1 v);[apply ArithmeticExponentLaws.lower|apply height_monotone;lia]. }
 pose(norms:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A B mm(and_left _ _ _ cert)).
 pose(bound:=ArithmeticFusedPaidCopyBounds.position G arg_pass n x last len H index y v arg_size loc).
 pose(past:=ArithmeticFusedPaidCopyBounds.firing G body_pass n t x word steps F v (and_left _ _ _ body_budget)run).
 pose(zb:=ArithmeticFusedPaidCopyBounds.digit G(class_pass 0)L Zero Z v(and_left _ _ _ class_budget)
   (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ walk)).
 pose(pay:=height_monotone (1264+652)3413 ltac:(lia)G v).
 assert(bs:derives G(Le(iterate 1264 v0)(syntax_bound M)))by(unfold v0;rewrite <-iterate_add;exact(transitive _ _ _ _ pay(and_left _ _ _ space))).
 assert(bn:derives G(Le(iterate 1264 v0)(normal_bound M)))by(unfold v0;rewrite <-iterate_add;exact(transitive _ _ _ _ pay(and_right _ _ _ space))).
 pose(scn:=scope G M v n).
 pose(sy:=ArithmeticFusedPhysicalDigitScope.at_price G M arg_pass n x last len H index y v mm fa sx loc nb(and_right _ _ _ bound)(and_left _ _ _ space)).
 pose(so:=scn(s 3)mm(and_left _ _ _ space)nb(transitive _ _ _ _ ub top)(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(st:=scope G M v(Succ n)t mm(and_left _ _ _ space)ns tb(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cert)))).
 pose(sB:=scope G M v(Succ n)B mm(and_left _ _ _ space)ns bb(and_right _ _ _ norms)).
 pose(yy:=transitive _ _ _ _ (and_right _ _ _ bound)(increasing 650 G v0)).
 unfold priced_return;apply and_intro.
 {apply and_intro;[exact(and_right _ _ _ bound)|apply and_intro].
  - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|eapply left_equality;[exact fn|exact ub]].
  - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound G _ _ Natural[cb;j]1(and_right _ _ _ (and_right _ _ _ ranks)))|exact(and_left _ _ _ bd)]. }
 apply and_intro;[exact cert|]. change 1752 with (1100+652);rewrite iterate_add;apply and_intro.
 - eapply(ArithmeticFusedPaidFiringRead.at_digit G M M body_pass arg_pass v0 n t x F word steps last H len index y _
   mm mm fb fa sx st sy nb (and_left _ _ _ bound)tb yy (transitive _ _ _ _ (and_right _ _ _ past)(increasing 301 G v0))
   (ArithmeticFusedPaidCopyBounds.cost G body_pass whole steps v body_budget(and_left _ _ _ past))nfF bs bn run loc).
   exact(ArithmeticFusedCalleeReceipt.physical G M v0 n y t F mm sy st nb yy tb bs).
 - exact(ArithmeticFusedPaidCopiedReturn.priced_classifier_at_cut G Q M arg_pass class_pass v0 n(s 2)B x old fresh last H len index y Z
   (s 3)original cod script terminal rounds L W R mq mm fa
   (ArithmeticFusedPaidCopyBounds.cost G class_pass rounds rounds v class_budget(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ walk))
   bs bn (transitive _ _ _ _ (and_left _ _ _ bd)top)(transitive _ _ _ _ (and_right _ _ _ bd)top)
   (transitive _ _ _ _ ub top)nb bb yy (transitive _ _ _ _ zb(increasing 301 G v0))so sx sy sB k head nz edge loc mr sub0 sub1 fc walk).
Qed.

Theorem priced_at_product G Q P T S budget v r p q root s D C V0 U V ca i cb j A t B
 body_pass arg_pass class_pass x last len H index y F Z word steps whole original script cod old fresh terminal W R rounds L
 (M:=dst P T S)(n:=s 0)
 (base:basis G Q P T S budget v r p q root s D C)(pt:derives G(point Q P r n(s 2)(s 1)D(s 3)V0))
 (before:derives G(Eq(r 3)(pi U V)))(ranks:derives G(grade Q(r 0)(r 1)U V ca i cb j))
 (fn:derives G(Eq(s 3)(lam A t)))(visible:derives G(Eq V0(pi A B)))
 (fb:derives G(fr body_pass))(fa:derives G(fr arg_pass))(fc:derives G(fr class_pass))
 (body_budget:derives G(fee body_pass whole v))(arg_size:derives G(Le(arg_pass 0)(iterate 650 v)))(class_budget:derives G(fee class_pass rounds v))
 (sx:sc G n x)(ny:derives G(nf M n y))(nfF:derives G(nf M n F))(nz:derives G(nf M n Z))
 (run:derives G(next body_pass n t x word steps F))(loc:derives G(pos arg_pass n x last len H index y))
 (head:derives G(read Q(Succ n)original script cod))(edge:adv G n B x old fresh)
 (mr:derives G(model W R(Succ W)))(sub0:derives G(fact R(Succ W)Substitute[s 2;s 3;original;old]))
 (sub1:derives G(fact R(Succ W)Substitute[s 2;s 3;cod;terminal]))
 (walk:derives G(hist(class_pass 0)(class_pass 5)n terminal Z rounds L)):
 derives G(priced_return M v n D y A t B F Z ca i cb j).
Proof. exact(physical_at_product G Q P T S budget v r p q root s D C V0 U V ca i cb j A t B body_pass arg_pass class_pass x last len H index y F Z word steps whole original script cod old fresh terminal W R rounds L
 base pt before ranks fn visible fb fa fc body_budget arg_size class_budget sx nfF nz run loc head edge mr sub0 sub1 walk). Qed.

Theorem at_product G Q P T S budget v r p q root s D C V0 U V ca i cb j A t B
 body_pass arg_pass class_pass x last len H index y F Z word steps whole original script cod old fresh terminal W R rounds L
 (M:=dst P T S)(n:=s 0)
 (base:basis G Q P T S budget v r p q root s D C)(pt:derives G(point Q P r n(s 2)(s 1)D(s 3)V0))
 (before:derives G(Eq(r 3)(pi U V)))(ranks:derives G(grade Q(r 0)(r 1)U V ca i cb j))
 (fn:derives G(Eq(s 3)(lam A t)))(visible:derives G(Eq V0(pi A B)))
 (fb:derives G(fr body_pass))(fa:derives G(fr arg_pass))(fc:derives G(fr class_pass))
 (body_budget:derives G(fee body_pass whole v))(arg_size:derives G(Le(arg_pass 0)(iterate 650 v)))(class_budget:derives G(fee class_pass rounds v))
 (sx:sc G n x)(ny:derives G(nf M n y))(nfF:derives G(nf M n F))(nz:derives G(nf M n Z))
 (run:derives G(next body_pass n t x word steps F))(loc:derives G(pos arg_pass n x last len H index y))
 (head:derives G(read Q(Succ n)original script cod))(edge:adv G n B x old fresh)
 (mr:derives G(model W R(Succ W)))(sub0:derives G(fact R(Succ W)Substitute[s 2;s 3;original;old]))
 (sub1:derives G(fact R(Succ W)Substitute[s 2;s 3;cod;terminal]))
 (walk:derives G(hist(class_pass 0)(class_pass 5)n terminal Z rounds L)):
 derives G(returned M n D y A t B F Z ca i cb j).
Proof.
 pose(observed:=priced_at_product G Q P T S budget v r p q root s D C V0 U V ca i cb j A t B
 body_pass arg_pass class_pass x last len H index y F Z word steps whole original script cod old fresh terminal W R rounds L
 base pt before ranks fn visible fb fa fc body_budget arg_size class_budget sx ny nfF nz run loc head edge mr sub0 sub1 walk).
 pose(fields:=and_right _ _ _ observed). pose(reads:=and_right _ _ _ fields).
 apply and_intro;[exact(and_left _ _ _ fields)|apply and_intro;apply ArithmeticFusedCalleeReceipt.forget with(w:=iterate 1752 v);
 [exact(and_left _ _ _ reads)|exact(and_right _ _ _ reads)]].
Qed.

Theorem compare G M n D y A t B F Z expected ca i cb j
 (mm:derives G(conditions M))(r:derives G(returned M n D y A t B F Z ca i cb j))(operand:derives G(typed M n D y A))
 (safe:derives G(Imp(ArithmeticTypedEnvironmentSyntax.lambda y)(Le i(Succ Zero))))(seen:derives G(ty M n D F expected)):
 derives G(Eq Z expected).
Proof.
 pose(cert:=and_left _ _ _ r). pose(scripts:=and_right _ _ _ r).
 exact(ArithmeticFusedPaidClassifierAgreement.compare G M n D y A t B F Z expected ca i cb j mm
   (and_left _ _ _ cert)(and_right _ _ _ cert)operand safe(and_left _ _ _ scripts)(and_right _ _ _ scripts)seen).
Qed.
End ArithmeticFusedRetainedPaidReturn.
Print Assumptions ArithmeticFusedRetainedPaidReturn.at_product.
Print Assumptions ArithmeticFusedRetainedPaidReturn.compare.
Print Assumptions ArithmeticFusedRetainedPaidReturn.priced_at_product.
Print Assumptions ArithmeticFusedRetainedPaidReturn.physical_at_product.
