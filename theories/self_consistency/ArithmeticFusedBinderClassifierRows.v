(** A normal replacement in an application-free classifier gives a diagonal read in the designated checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax
 ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticProjectedNestedHistories
 ArithmeticWorkerBodyAtomicSubstitution ArithmeticWorkerBodyAtomicSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroApplication ArithmeticTermTowerBounds
 ArithmeticFusedBinderSubstitutionNormal ArithmeticBinderSkeletonGrammar ArithmeticBinderSkeletonCertified ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticDevelopedNeutralRows ArithmeticDevelopedGapPrice ArithmeticCapturedBinderRows ArithmeticCapturedBetaEndpoint ArithmeticSuccessorDeductions.
Module ArithmeticFusedBinderClassifierRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation smove:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Ltac fee m H:=let v:=fresh in pose proof(m _ H)as v;cbn [rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation output:=ArithmeticDevelopedNeutralRows.output.
Local Abbreviation models:=ArithmeticWorkerBodyAtomicSyntax.models.
Local Abbreviation rawsub:=ArithmeticWorkerBodyAtomicSyntax.sub.
Lemma certified G P W R L t n k u y (ms:derives G(models P W R))(bound:derives G(Le t L))(grammar:derives G(pure L t))
 (sub0:derives G(rawsub W R k u t y))(norm:derives G(nf P n u))(scoped:derives G(fact R(Succ W)Scope[Succ n;t]))(cut:derives G(Le k n)):
 derives G(nf P n y).
Proof.
 eapply ex_elim;[exact(ArithmeticBinderSkeletonGrammar.models G L)|].
 pose proof(renaming _ _ S ms)as mm;rewrite ArithmeticWorkerBodyAtomicSyntax.models_rename in mm.
 pose proof(renaming _ _ S grammar)as gg;rewrite ArithmeticBinderSkeletonCertified.pure_rename in gg.
 pose proof(renaming _ _ S sub0)as rr;unfold rawsub,ArithmeticWorkerBodyAtomicSyntax.sub in rr;rewrite fact_rename in rr.
 pose proof(renaming _ _ S norm)as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 pose proof(renaming _ _ S scoped)as ss;rewrite fact_rename in ss.
 unfold shift_formula;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 eapply(ArithmeticFusedBinderSubstitutionNormal.original _ (rename_parameters S P)(shift_term W)(shift_term R)(shift_term L)(Var 0)(shift_term t)(shift_term n)(shift_term k)(shift_term u)(shift_term y)).
 - apply under;exact mm.
 - eapply and_right;apply here.
 - apply under;exact(renaming _ _ S bound).
 - eapply ArithmeticBinderSkeletonCertified.at_table;[apply under;exact gg|eapply and_left;apply here|eapply and_right;apply here].
 - apply under;exact rr.
 - apply under;exact nn.
 - apply under;exact ss.
 - apply under;exact(renaming _ _ S cut).
Qed.
Definition at_value G K Q L0 v n k u t y X (mk:derives G(conditions K))(mq:derives G(conditions Q))
 (nu:derives G(nf Q n u))(bound:derives G(Le t L0))(grammar:derives G(pure L0 t))(cut:derives G(Le k n))
 (bn:derives G(Le n v))(bt:derives G(Le t v))(st:sc G(Succ n)t)(raw:val G v n k u t y)
 (sy:derives G(Le(it 306 v)(syntax_bound K)))(nr:derives G(Le(it 306 v)(normal_bound K)))(go:output G K n k u t X):derives G X.
Proof.
 pose(W:=it 153 v). pose(B:=sum[syntax_bound Q;normal_bound Q;W]).
 pose(mr:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ raw).
 pose(scope:=ArithmeticProjectedRawInput.small G W _ (Succ n)t v mr st(ArithmeticSuccessorDeductions.successor_monotone _ _ _ bn)(successor_right _ _ _ bt)(ArithmeticProjectedRawInput.low_cost _ _)).
 eapply(ArithmeticSourceModelWitnesses.with_model G B);intros J f R A H D m _ _ _ _ mh.
 pose(C:=ArithmeticTypedModelSyntax.instance(rn f B)R A H D).
 assert(s:derives J(Le(rn f B)(syntax_bound C)))by apply ArithmeticTypedModelSyntax.syntax_cover.
 assert(a:derives J(Le(rn f B)(normal_bound C)))by apply ArithmeticTypedModelSyntax.normal_cover.
 assert(includes:forall E,derives G(conditions E)->derives G(Le(syntax_bound E)B)->derives G(Le(normal_bound E)B)->derives J(inc(rename_parameters f E)C)).
 { intros E me sx ax;apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;lift m me conditions_rename|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mh|apply and_intro]];
   eapply transitive;[exact(m _ sx)|exact s|exact(m _ ax)|exact a]. }
 pose(j:=includes Q mq ltac:(unfold B;ArithmeticFusedZeroSelection.pick)ltac:(unfold B;ArithmeticFusedZeroSelection.pick)).
 pose(R0:=ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ raw).
 pose(w:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw).
 assert(models:derives J(ArithmeticWorkerBodyAtomicSyntax.models C(rn f W)(rn f R0))).
 {apply and_intro;[exact mh|apply and_intro;[lift m mr model_rename|apply(m(Le W B));unfold B;ArithmeticFusedZeroSelection.pick]]. }
 assert(norm:derives J(nf C(rn f n)(rn f y))).
 { eapply(certified J C(rn f W)(rn f R0)(rn f L0)(rn f t)(rn f n)(rn f k)(rn f u)(rn f y));[exact models|exact(m _ bound)|lift m grammar ArithmeticBinderSkeletonCertified.pure_rename| | |lift m scope fact_rename|exact(m _ cut)].
   - lift m (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ raw) fact_rename.
   - eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ j);lift m nu ArithmeticHereditaryNormalSyntax.normal_rename. }
 eapply(ArithmeticDevelopedGapPrice.fixed J(rename_parameters f K)C(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)_ ltac:(lift m mk conditions_rename)mh norm
 ltac:(fee m sy)ltac:(fee m nr)(m _ bn)w).
 intros L g d more row0;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in row0;repeat rewrite rename_term_comp in row0.
 exact(go L _ (rn (fun i=>g(f i)) y)d(join _ _ _ _ _ m more)row0).
Qed.
Theorem fixed G K P Q L0 v n k u t X (mk:derives G(conditions K))(mp:derives G(conditions P))(mq:derives G(conditions Q))
 (nu:derives G(nf Q n u))(nt:derives G(nf P(Succ n)t))(bound:derives G(Le t L0))(grammar:derives G(pure L0 t))(cut:derives G(Le k n))
 (bn:derives G(Le n v))(bu:derives G(Le u v))(bt:derives G(Le t v))
 (sy:derives G(Le(it 306 v)(syntax_bound K)))(nr:derives G(Le(it 306 v)(normal_bound K)))(go:output G K n k u t X):derives G X.
Proof.
 eapply(ArithmeticProjectedNormalInputs.with_inputs G P Q n u t X (ArithmeticTypedSourceTransfer.joint _ _ mp)(ArithmeticTypedSourceTransfer.joint _ _ mq)nt nu).
 intros J f m su st. eapply(ArithmeticProjectedRawInput.observe J(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)_ su st(m _ cut)(m _ bn)(m _ bu)(m _ bt)).
 intros L g y more raw;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in raw.
 pose(h:=join _ _ _ _ _ m more). pose(fg:=fun j=>g(f j)).
 pose(ts:=smove _ _ _ _ _ more st);cbn [rename_term]in ts;repeat rewrite rename_term_comp in ts.
 eapply(at_value L(rename_parameters fg K)(rename_parameters fg Q)(rn fg L0)(rn fg v)(rn fg n)(rn fg k)(rn fg u)(rn fg t)y _
 ltac:(lift h mk conditions_rename)ltac:(lift h mq conditions_rename)
 ltac:(lift h nu ArithmeticHereditaryNormalSyntax.normal_rename)
 (h _ bound)ltac:(lift h grammar ArithmeticBinderSkeletonCertified.pure_rename)
 (h _ cut)(h _ bn)(h _ bt)ts raw ltac:(fee h sy)ltac:(fee h nr)).
 intros Y l x d after rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in rd;repeat rewrite rename_term_comp in rd.
 exact(go Y _ x d(join _ _ _ _ _ h after)rd).
Qed.
End ArithmeticFusedBinderClassifierRows.
Print Assumptions ArithmeticFusedBinderClassifierRows.fixed.
