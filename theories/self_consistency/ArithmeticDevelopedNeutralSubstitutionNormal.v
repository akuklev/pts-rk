(** Normality of the actual substitution result for a normal non-lambda operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax
 ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticProjectedNestedHistories
 ArithmeticWorkerBodyAtomicSubstitution ArithmeticWorkerBodyAtomicSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroApplication ArithmeticTermTowerBounds
 ArithmeticDevelopedGapPrice ArithmeticCapturedBinderRows ArithmeticCapturedBetaEndpoint ArithmeticSuccessorDeductions.
Module ArithmeticDevelopedNeutralSubstitutionNormal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation smove:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Ltac fee m H:=let v:=fresh in pose proof(m _ H)as v;cbn [rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
Theorem at_value G P Q v n k u t y X (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (nu:derives G(nf Q n u))(nt:derives G(nf P(Succ n)t))(nl:derives G(Not(lambda u)))(cut:derives G(Le k n))
 (bn:derives G(Le n v))(bt:derives G(Le t v))(st:sc G(Succ n)t)(raw:val G v n k u t y)
 (go:forall J f C,mv G J f->derives J(conditions C)->derives J(nf C(rn f n)(rn f y))->derives J(rename_formula f X)):derives G X.
Proof.
 pose(W:=it 153 v). pose(B:=sum[syntax_bound P;normal_bound P;syntax_bound Q;normal_bound Q;W]).
 pose(mr:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ raw).
 pose(scope:=ArithmeticProjectedRawInput.small G W _ (Succ n)t v mr st(ArithmeticSuccessorDeductions.successor_monotone _ _ _ bn)(successor_right _ _ _ bt)(ArithmeticProjectedRawInput.low_cost _ _)).
 pose(atom:=ArithmeticFusedZeroApplication.normal_nonlambda G Q n u mq nu nl).
 eapply(ArithmeticSourceModelWitnesses.with_model G B);intros J f R A H D m _ _ _ _ mh.
 pose(C:=ArithmeticTypedModelSyntax.instance(rn f B)R A H D).
 assert(s:derives J(Le(rn f B)(syntax_bound C)))by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert(a:derives J(Le(rn f B)(normal_bound C)))by apply ArithmeticTypedModelSyntax.normal_cover.
 assert(includes:forall E,derives G(conditions E)->derives G(Le(syntax_bound E)B)->derives G(Le(normal_bound E)B)->derives J(inc(rename_parameters f E)C)).
 { intros E me sx ax;apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift m me conditions_rename|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mh|apply and_intro]];
   eapply transitive;[exact(m _ sx)|exact s|exact(m _ ax)|exact a]. }
 pose(i:=includes P mp ltac:(unfold B;ArithmeticFusedZeroSelection.pick)ltac:(unfold B;ArithmeticFusedZeroSelection.pick)).
 pose(j:=includes Q mq ltac:(unfold B;ArithmeticFusedZeroSelection.pick)ltac:(unfold B;ArithmeticFusedZeroSelection.pick)).
 pose(R0:=ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ raw).
 assert(models:derives J(ArithmeticWorkerBodyAtomicSyntax.models C(rn f W)(rn f R0))).
 {apply and_intro;[exact mh|apply and_intro;[lift m mr model_rename|apply(m(Le W B));unfold B;ArithmeticFusedZeroSelection.pick]]. }
 assert(norm:derives J(nf C(rn f n)(rn f y))).
 { eapply(ArithmeticWorkerBodyAtomicSubstitution.original J true C(rn f W)(rn f R0)(rn f t)(rn f n)(rn f k)(rn f u)(rn f y));[exact models| | | |lift m scope fact_rename|exact(m _ cut)].
   - lift m (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ raw) fact_rename.
   - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact i|lift m nt ArithmeticHereditaryNormalSyntax.normal_rename].
   - eapply ArithmeticTypedSourceTransfer.auxiliary;[exact j|lift m atom ArithmeticNormalizedFacts.fact_rename]. }
 exact(go J f C m mh norm).
Qed.
End ArithmeticDevelopedNeutralSubstitutionNormal.
Print Assumptions ArithmeticDevelopedNeutralSubstitutionNormal.at_value.
