(** At any cutoff, substitution of a normal non-lambda into any normal
    expression has a diagonal reading. Its price uses only the depth and
    the two original term codes, independently of their normality observers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax
 ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticProjectedNestedHistories
 ArithmeticWorkerBodyAtomicSubstitution ArithmeticWorkerBodyAtomicSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroApplication ArithmeticTermTowerBounds
 ArithmeticDevelopedGapPrice ArithmeticCapturedBinderRows ArithmeticCapturedBetaEndpoint ArithmeticSuccessorDeductions ArithmeticDevelopedNeutralSubstitutionNormal.
Module ArithmeticDevelopedNeutralRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation smove:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Ltac fee m H:=let v:=fresh in pose proof(m _ H)as v;cbn [rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
Definition output G K n k u t X:=forall J f y d,mv G J f->derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f t)y d y)->derives J(rename_formula f X).
Definition at_value G K P Q v n k u t y X (mk:derives G(conditions K))(mp:derives G(conditions P))(mq:derives G(conditions Q))
 (nu:derives G(nf Q n u))(nt:derives G(nf P(Succ n)t))(nl:derives G(Not(lambda u)))(cut:derives G(Le k n))
 (bn:derives G(Le n v))(bt:derives G(Le t v))(st:sc G(Succ n)t)(raw:val G v n k u t y)
 (sy:derives G(Le(it 306 v)(syntax_bound K)))(nr:derives G(Le(it 306 v)(normal_bound K)))(go:output G K n k u t X):derives G X.
Proof.
 eapply(ArithmeticDevelopedNeutralSubstitutionNormal.at_value G P Q v n k u t y X mp mq nu nt nl cut bn bt st raw).
 intros J f C m mh norm.
 pose(w:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw).
 eapply(ArithmeticDevelopedGapPrice.fixed J(rename_parameters f K)C(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)_ ltac:(lift m mk conditions_rename)mh norm
 ltac:(fee m sy)ltac:(fee m nr)(m _ bn)w).
 intros L g d more row0;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in row0;repeat rewrite rename_term_comp in row0.
 exact(go L _ (rn (fun i=>g(f i)) y)d(join _ _ _ _ _ m more)row0).
Qed.
Theorem fixed G K P Q v n k u t X (mk:derives G(conditions K))(mp:derives G(conditions P))(mq:derives G(conditions Q))
 (nu:derives G(nf Q n u))(nt:derives G(nf P(Succ n)t))(nl:derives G(Not(lambda u)))(cut:derives G(Le k n))
 (bn:derives G(Le n v))(bu:derives G(Le u v))(bt:derives G(Le t v))
 (sy:derives G(Le(it 306 v)(syntax_bound K)))(nr:derives G(Le(it 306 v)(normal_bound K)))(go:output G K n k u t X):derives G X.
Proof.
 eapply(ArithmeticProjectedNormalInputs.with_inputs G P Q n u t X (ArithmeticTypedSourceTransfer.joint _ _ mp)(ArithmeticTypedSourceTransfer.joint _ _ mq)nt nu).
 intros J f m su st. eapply(ArithmeticProjectedRawInput.observe J(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)_ su st(m _ cut)(m _ bn)(m _ bu)(m _ bt)).
 intros L g y more raw;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in raw.
 pose(h:=join _ _ _ _ _ m more). pose(fg:=fun j=>g(f j)).
 pose(ts:=smove _ _ _ _ _ more st);cbn [rename_term]in ts;repeat rewrite rename_term_comp in ts.
 eapply(at_value L(rename_parameters fg K)(rename_parameters fg P)(rename_parameters fg Q)(rn fg v)(rn fg n)(rn fg k)(rn fg u)(rn fg t)y _
 ltac:(lift h mk conditions_rename)ltac:(lift h mp conditions_rename)ltac:(lift h mq conditions_rename)
 ltac:(lift h nu ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift h nt ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(pose proof(h _ nl)as no;unfold Not in no;cbn [rename_formula]in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no;exact no)
 (h _ cut)(h _ bn)(h _ bt)ts raw ltac:(fee h sy)ltac:(fee h nr)).
 intros Y l x d after rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in rd;repeat rewrite rename_term_comp in rd.
 exact(go Y _ x d(join _ _ _ _ _ h after)rd).
Qed.
End ArithmeticDevelopedNeutralRows.
Print Assumptions ArithmeticDevelopedNeutralRows.fixed.
