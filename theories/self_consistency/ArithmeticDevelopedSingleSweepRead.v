(** Construct the compact ReadN row for a substituted term whenever its
    actual first parallel step reaches a normal endpoint. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticTermTowerBounds ArithmeticParallelPassObservation ArithmeticParallelPassBounds
 ArithmeticParallelPassInduction ArithmeticParallelPassExistence ArithmeticParallelPassData ArithmeticParallelPassModels ArithmeticParallelPassFunctionality
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyParallelProgram ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceSuperReplayHeight ArithmeticNeutralTraceReadback
 ArithmeticDevelopedSweepReadPrice ArithmeticFusedMarkedOperandSweep ArithmeticDevelopedCompactPackage ArithmeticCapturedBinderRows
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticConstructedStandardReadbackSyntax
 ArithmeticNormalHistorySyntax ArithmeticDiscreteOrder ArithmeticNeutralSquarePrice ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticDevelopedSingleSweepRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation rm:=rename_parameters. Local Abbreviation it:=iterate.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation pass:=ArithmeticParallelPassObservation.actual. Local Abbreviation bound:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation pack:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation bill:=ArithmeticNeutralTraceReadback.budget. Local Abbreviation one:=(Succ Zero).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque iterate.
Lemma in_tables G B p q n t z (tables:derives G(ready B p))(machine:derives G(frame q))
 (seen:derives G(obs q n t z))(fit:derives G(Le(Add n t) B))(source:sc G n t):
 derives G(And(pass(sh B p)n t z)(Le z(bound B))).
Proof.
 destruct source as [W [R [model0 source]]].
 pose(all0:=ArithmeticParallelPassInduction.total G B p n t tables fit(ArithmeticParallelPassExistence.scoped G W R B p n t model0 tables fit source)).
 eapply ArithmeticParallelPassData.open_result;[exact all0|].
 intros J f y more result.
 pose(B1:=rn f B);pose(p1:=ArithmeticParallelPassBounds.acted f p).
 pose(q1:=sh B1 p1).
 pose(mp:=ArithmeticTypedSourceParallelContractum.shared_model J B1 p1 ltac:(lift more tables ArithmeticParallelPassBounds.ready_rename)).
 pose(step:=and_left _ _ _ (and_right _ _ _ result)).
 pose(same:=ArithmeticParallelPassFunctionality.observed J q1(rr f q)(rn f n)(rn f t)y(rn f z)mp
   ltac:(lift more machine ArithmeticParallelPassObservation.frame_rename)(or_right _ _ _ step)
   ltac:(lift more seen ArithmeticParallelPassObservation.obs_rename)).
 cbn [rename_formula];rewrite ArithmeticParallelPassObservation.actual_rename,ArithmeticWorkerBodyRankOneResult.code_rename.
 unfold ArithmeticParallelPassObservation.actual at 1;change (derives J(And(ArithmeticWorkerBodyParallelProgram.pass
   (rn f(ArithmeticParallelPassBounds.runs B))(rn f(p 4))(rn f n)(rn f t)(rn f z))(Le(rn f z)(bound B1)))).
 rewrite ArithmeticParallelPassBounds.runs_rename.
 change (derives J(And(pass q1(rn f n)(rn f t)(rn f z))(Le(rn f z)(bound B1)))).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact step];eqs|eapply left_equality;[exact same|exact(and_left _ _ _ result)]].
Qed.
Local Abbreviation offer:=ArithmeticDevelopedCompactPackage.offer.
Lemma from_step G K Z v p n k u t y z goal
 (B:=it 155 v)(q:=sh B p)(raw:val G v n k u t y)(depth:derives G(Le n v))
 (tables:derives G(ready B p))(step:derives G(pass q n y z))(limit:derives G(Le z(bound B)))
 (normal:derives G(nf Z n z))(mz:derives G(conditions Z))(mk:derives G(conditions K))(cash:derives G(funded v K))
 (go:offer G K n k u t y z goal):derives G goal.
Proof.
 pose(mp:=ArithmeticTypedSourceParallelContractum.shared_model G B p tables).
 pose(history:=ArithmeticFusedMarkedOperandSweep.single_history G q n y z step).
 pose(yt:=ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ raw).
 assert(lower:derives G(Le y(q 0))).
 { eapply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ Context [n;y;z] 1 step). }
 pose(trace:=ArithmeticFusedMarkedOperandSweep.single_pass G q n y z step).
 pose(package:=ArithmeticNeutralTraceReadback.read G q v n y z one Z mp mz normal(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ raw)
   ltac:(eapply transitive;[exact depth|apply increasing])
   ltac:(eapply transitive;[exact yt|apply(height_monotone 153 256);lia])lower trace).
 pose(zz:=transitive _ _ _ _ limit(ArithmeticTypedSourceSuperReplayHeight.output G B)).
 unfold B in zz;rewrite <-iterate_add in zz.
 pose(fee:=ArithmeticDevelopedSweepReadPrice.fee G v p n z one
    ltac:(eapply transitive;[exact depth|apply increasing]) zz
    (ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ history)).
 eapply(ArithmeticDevelopedCompactPackage.install G K (it 153 v)(ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ raw)(it 850 v)(bill q n z one v)n k u t y z goal mk
   (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ raw)
   ltac:(eapply transitive;[apply(height_monotone 153 850);lia|exact(and_left _ _ _ cash)])
   (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ raw)package fee(and_left _ _ _ cash)(and_right _ _ _ cash)go).
Qed.
Theorem at_normal G K Z v q n k u t y z goal (raw:val G v n k u t y)(depth:derives G(Le n v))
 (machine:derives G(frame q))(seen:derives G(obs q n y z))(mz:derives G(conditions Z))(normal:derives G(nf Z n z))
 (mk:derives G(conditions K))(cash:derives G(funded v K))(go:offer G K n k u t y z goal):derives G goal.
Proof.
 eapply(ArithmeticParallelPassModels.all_tables G(it 155 v));intros J f p more _ tables.
 rewrite iterate_rename in tables.
 pose(raw1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more raw).
 pose(nn:=more _ depth).
 assert(small:derives J(Le(Add(rn f n)(rn f y))(it 155(rn f v)))).
 { rewrite(iterate_add 2 153);apply sum_bound;[eapply transitive;[exact nn|apply increasing]|exact(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ raw1)]. }
 pose(paid:=in_tables J(it 155(rn f v))p(rr f q)(rn f n)(rn f y)(rn f z)tables ltac:(lift more machine ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift more seen ArithmeticParallelPassObservation.obs_rename)small(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ raw1)).
 eapply(from_step J(rm f K)(rm f Z)(rn f v)p(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)(rn f z)_ raw1 nn tables
   (and_left _ _ _ paid)(and_right _ _ _ paid)ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename)
   ltac:(lift more mz conditions_rename)ltac:(lift more mk conditions_rename)ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren)).
 intros L j d next row;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in row.
 exact(go L _ d(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)row).
Qed.
End ArithmeticDevelopedSingleSweepRead.
Print Assumptions ArithmeticDevelopedSingleSweepRead.in_tables.
Print Assumptions ArithmeticDevelopedSingleSweepRead.at_normal.
