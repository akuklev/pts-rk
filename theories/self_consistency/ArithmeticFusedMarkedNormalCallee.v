(** Construct both physical outputs at the typed normal operand. Neither
    output term nor either substitution script is an input. The resulting
    lower row can be compared with an earlier caller along its history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassBounds ArithmeticParallelPassObservation
 ArithmeticParallelPassData ArithmeticParallelPassModels ArithmeticParallelPassExistence ArithmeticParallelPassInduction ArithmeticProjectedRawInput
 ArithmeticTypedSourceParallelContractum ArithmeticWorkerBodyParallelProgram ArithmeticParallelNormalEndpoint ArithmeticFusedHigherSweepFresh
 ArithmeticFusedMarkedOperandSweep ArithmeticFusedHigherReturnCost ArithmeticFusedOuterSourceSelect ArithmeticSourceBinderOffsets
 ArithmeticCapturedLiteralEntry ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedCallerReturn ArithmeticFusedMarkedCalleeGrades
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedProductFrame ArithmeticFusedCompactVariableOrigin ArithmeticRankedLookupInterfaces
 ArithmeticTypedEnvironmentSyntax ArithmeticCapturedDependentApplication ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticTypedSourcePackets ArithmeticFusedZeroSelection ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDiscreteOrder
 ArithmeticGreedyBetaInterfaces ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct ArithmeticLambdaWorkerProfile
 ArithmeticFusedHigherSweepWorker ArithmeticParallelPassViewSyntax.
Module ArithmeticFusedMarkedNormalCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation pass:=ArithmeticParallelPassObservation.frame. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation edge:=ArithmeticParallelPassObservation.actual. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation fire:=ArithmeticFusedMarkedOperandSweep.firing.
Local Abbreviation one:=(Succ Zero). Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation input:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation val:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation slot:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation answer:=ArithmeticFusedMarkedCalleeHistory.answer.

Lemma stationary G P n y Z (mp:derives G(conditions P))(normal:derives G(nf P n y))(sy:sc G n y)
 (use:forall J f q,mv G J f->derives J(pass q)->derives J(edge q(rn f n)(rn f y)(rn f y))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(B:=Add n y);eapply (ArithmeticParallelPassModels.all_tables G B);intros J f p m _ tables.
 pose (b:=rn f B). pose (q:=shared b p). pose (fq:=ArithmeticTypedSourceParallelContractum.shared_model J b p tables).
 destruct (sc_up _ _ _ _ _ m sy) as [W [R [mr ss]]].
 assert (small:derives J(Le(Add(rn f n)(rn f y))b)) by apply reflexive.
 pose (accepted:=ArithmeticParallelPassInduction.total J b p (rn f n)(rn f y)tables small
   (ArithmeticParallelPassExistence.scoped J W R b p (rn f n)(rn f y)mr tables small ss)).
 eapply (ArithmeticParallelPassData.open_result _ _ _ _ _ _ accepted);intros K g u more row;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun i=>g(f i)). pose (both:=join _ _ _ _ _ m more). pose (q1:=ren g q).
 assert (actual:derives K(edge q1(rn fg n)(rn fg y)u)).
 { change (derives K(ArithmeticWorkerBodyParallelProgram.pass (rn g(ArithmeticParallelPassBounds.runs b))(rn g(p 4))(rn fg n)(rn fg y)u)).
   unfold fg;rewrite ArithmeticParallelPassBounds.runs_rename,<-(rename_term_comp n g f),<-(rename_term_comp y g f).
   exact (and_left _ _ _ (and_right _ _ _ row)). }
 pose(mq:=ltac:(lift more fq ArithmeticParallelPassObservation.frame_rename):derives K(pass q1)).
 pose(eq0:=ArithmeticParallelNormalEndpoint.from_normal K(rename_parameters fg P)q1(rn fg n)(rn fg y)u one
   ltac:(lift both mp conditions_rename) mq ltac:(lift both normal ArithmeticHereditaryNormalSyntax.normal_rename)
   (ArithmeticFusedMarkedOperandSweep.single_pass _ _ _ _ _ actual)).
 eapply (use K fg q1 both mq). eapply ArithmeticFactTransport.transport;[|exact actual];repeat first[split|apply eq_reflexivity|exact eq0|exact tt].
Qed.

Definition two G n y t C Z:=forall J f p q au az u z,mv G J f->derives J(pass p)->derives J(pass q)->
 derives J(fire p(rn f n)(rn f t)(rn f y)au u)->derives J(fire q(rn f n)(rn f C)(rn f y)az z)->derives J(rename_formula f Z).

Lemma firings G n y t C Z (sy:sc G n y)(st:sc G(Succ n)t)(sc0:sc G(Succ n)C)(use:two G n y t C Z):derives G Z.
Proof.
 eapply (ArithmeticFusedHigherSweepFresh.choose G n t y Z st sy);intros J f p au u m fp raw d.
 eapply (ArithmeticFusedHigherSweepFresh.choose J (rn f n)(rn f C)(rn f y)(rename_formula f Z)(sc_up _ _ _ _ _ m sc0)(sc_up _ _ _ _ _ m sy)).
 intros K g q az z more fq raw1 d1;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun k=>g(f k)). pose (both:=join _ _ _ _ _ m more).
 pose proof(more _ raw)as op;rewrite ArithmeticParallelPassViewSyntax.contracted_rename,!rename_term_comp in op.
 pose proof(more _ d)as step0;rewrite ArithmeticParallelPassObservation.actual_rename,rename_term_comp in step0.
 rewrite !rename_term_comp in raw1;rewrite rename_term_comp in d1.
 apply (use K fg (ren g p)q (rn g au)az(rn g u)z both ltac:(lift more fp ArithmeticParallelPassObservation.frame_rename) fq);
 apply and_intro;assumption.
Qed.

Definition issued G n D y A C t ca i cb j Z:=forall J f u z,mv G J f->
 answer J (slot (rn f n)(rn f D)(rn f y)(rn f A)(rn f C)u z(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f t)(rename_formula f Z).

Theorem row G P N v n D A t C y ca i cb j Z (mp:derives G(conditions P))(paid:derives G(room N v))
 (bs:derives G(Le(syntax_bound P)v))(bn:derives G(Le(normal_bound P)v))
 (arg:derives G(input P n D y A ca i))(low:derives G(Le i one))(src:derives G(work true P n D A t C cb))
 (num:derives G(val P cb j))(sy:sc G n y)(st:sc G(Succ n)t)(sc0:sc G(Succ n)C)
 (use:issued G n D y A C t ca i cb j Z):derives G Z.
Proof.
 pose(ny:=and_right _ _ _ (and_left _ _ _ arg)).
 eapply (stationary G P n y Z mp ny sy);intros J f s m fs e.
 eapply (firings J (rn f n)(rn f y)(rn f t)(rn f C)(rename_formula f Z)(sc_up _ _ _ _ _ m sy)
   (sc_up _ _ _ _ _ m st)(sc_up _ _ _ _ _ m sc0)).
 intros K g p q a b u z more fp fq body classifier. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun k=>g(f k)). pose (both:=join _ _ _ _ _ m more).
 rewrite !rename_term_comp in body;rewrite !rename_term_comp in classifier.
 pose proof(more _ e)as edge0;rewrite ArithmeticParallelPassObservation.actual_rename,!rename_term_comp in edge0.
 eapply (ArithmeticFusedMarkedOperandSweep.row K(rename_parameters fg P)(rename_parameters fg N)p q(ren g s)(rn fg n)(rn fg D)
   (rn fg A)(rn fg t)(rn fg C)(rn fg y)(rn fg y)(rn fg ca)(rn fg i)(rn fg cb)(rn fg j)a b u z _ (rn fg v));
 [lift both mp conditions_rename|lift both paid ArithmeticFusedHigherReturnCost.room_ren|exact (both _ bs)|exact (both _ bn)|
  lift both arg ArithmeticSourceBinderOffsets.input_ren|exact (both _ low)|lift both src ArithmeticFusedOuterSourceSelect.work_ren|
  unfold val in num;lift both num fact_rename|exact fp|exact fq|lift more fs ArithmeticParallelPassObservation.frame_rename|
  exact (sc_up _ _ _ _ _ both sy)|exact edge0|exact body|exact classifier|exact (use K fg u z both)].
Qed.
End ArithmeticFusedMarkedNormalCallee.
Print Assumptions ArithmeticFusedMarkedNormalCallee.stationary.
Print Assumptions ArithmeticFusedMarkedNormalCallee.row.
