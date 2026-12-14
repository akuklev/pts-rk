(** Follow the original child's paid read through its insertion path and
    the lifted sweep recorded by the physical contractum. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticSuperdevelopmentComparisonTables ArithmeticParallelPassObservation ArithmeticGuardedSubstitutionSweep ArithmeticDevelopedReadbackSupply
 ArithmeticFusedSymbolicScopedPass ArithmeticProjectedRawInput ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality
 ArithmeticDevelopedClassifierNormalPath ArithmeticDevelopedClassifierTravel ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedNormalArgument
 ArithmeticDevelopedComponentChecker ArithmeticDevelopedInsertionModels ArithmeticStandardReadbackBudget ArithmeticDevelopedSelectedContractum
 ArithmeticRankedRedexProgram ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticStampCopyProgram ArithmeticDevelopedCallerPrefix
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint.
Module ArithmeticDevelopedPhysicalOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation carry:=ArithmeticDevelopedReadbackSupply.carry. Local Abbreviation incl:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation final:=ArithmeticDevelopedReadbackSupply.final. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation actual:=ArithmeticParallelPassObservation.actual. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation coords:=ArithmeticDevelopedNormalArgument.coords.
Local Abbreviation vertex:=ArithmeticDevelopedClassifierOffsets.vertex. Local Abbreviation cert:=ArithmeticDevelopedClassifierTravel.certificate.
Local Abbreviation contract:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.

Lemma forward_pass G M p n t y d z target (mm:derives G(conditions M))(fp:derives G(frame p))
 (edge:derives G(actual p n t y))(rd:derives G(read M n t d z))(go:final G M true n z d y target):derives G target.
Proof.
 pose(W:=Add(p 0)(p 2)).
 eapply(ArithmeticSuperdevelopmentComparisonTables.tables G W Zero target);intros J f R H unused ext mr mh _.
 pose(step:=ArithmeticGuardedSubstitutionSweep.promote J(ren f p)(rn f W)R H(rn f n)(rn f t)(rn f y)
   ltac:(lift ext fp ArithmeticParallelPassObservation.frame_rename)mr mh
   (ArithmeticAdditionCancellation.extend_right J _ _)(ArithmeticDigitBounds.extend_left J _ _)
   ltac:(lift ext edge ArithmeticParallelPassObservation.actual_rename)).
 eapply(ArithmeticDevelopedReadbackSupply.forward J(rename_parameters f M)true(rn f n)(rn f t)(rn f d)(rn f z)(rn f y)
   (rn f W)(rn f W)R H _ ltac:(lift ext mm conditions_rename)ltac:(lift ext rd ArithmeticTypedSourcePackets.read_rename)
   mr mh(or_right _ _ _ step)(carry _ _ _ _ _ _ _ _ _ _ ext go)).
Qed.

Definition swept G M q n t mark y label d z target (mm:derives G(conditions M))(tab:derives G(tables q))
 (raw:derives G(model(q 3)(q 2)(Succ(q 3))))(ss:sc G n t)(edge:derives G(seen q n t mark y label))
 (rd:derives G(read M n t d z))(go:final G M true n z d y target):derives G target.
Proof.
 eapply(ArithmeticFusedSymbolicScopedPass.realize G q n t mark y label target tab raw edge ss).
 intros J f p ext fp op _.
 exact(forward_pass J(rename_parameters f M)p(rn f n)(rn f t)(rn f y)(rn f d)(rn f z)_
   ltac:(lift ext mm conditions_rename)fp op ltac:(lift ext rd ArithmeticTypedSourcePackets.read_rename)(carry _ _ _ _ _ _ _ _ _ _ ext go)).
Defined.

Definition residual G M m t y d target:=forall J f Q z j h e,mv G J f->derives J(conditions Q)->
 derives J(incl(rename_parameters f M)Q)->derives J(Le j(rn f d))->
 derives J(Le h(ArithmeticStandardReadbackBudget.normal_bound(rn f m)(rn f t)j))->derives J(Le e h)->
 derives J(read Q(rn f m)(rn f t)h z)->derives J(read Q(rn f m)(rn f y)e z)->derives J(rename_formula f target).

Theorem at_run G P M q n x B a L H m t C b U V j tag F l out label i s d z w target
 (mp:derives G(conditions P))(mm:derives G(conditions M))(travel:cert G(vertex n x B a L H)(vertex m t C b U V))
 (entry:derives G(read P n x d z))(fund:derives G(ArithmeticDevelopedComponentChecker.price M w))
 (nm:derives G(Le m w))(tm:derives G(Le t w))(dm:derives G(Le d w))
 (packet:ArithmeticDevelopedInsertionModels.packet G m t C b U V j)
 (tab:derives G(tables q))(raw:derives G(model(q 3)(q 2)(Succ(q 3))))
 (run:derives G(contract(fields q t tag i)F l m out label s))(go:residual G M m t(s 0)d target):derives G target.
Proof.
 pose(scope:=ArithmeticDevelopedInsertionModels.arg_scope _ _ _ _ _ _ _ _ packet).
 assert(edge:derives G(seen q m t tag(s 0)(s 1))) by exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ run))).
 eapply(ArithmeticDevelopedComponentChecker.in_checker G ArithmeticDevelopedClassifierNormalPath.Argument P M
   (coords n x B a L H)(coords m t C b U V)d z w target mp mm travel entry fund nm tm dm).
 intros J f u count h ext price cost rd.
 change(derives J(read(rename_parameters f M)(rn f m)(rn f t)h u))in rd.
 change(derives J(Le h(ArithmeticStandardReadbackBudget.normal_bound(rn f m)(rn f t)count)))in cost.
 pose proof(ext _ tab)as tq;unfold tables in tq;rewrite ArithmeticLiftedPassProgram.model_ren in tq.
 eapply(swept J(rename_parameters f M)(ren f q)(rn f m)(rn f t)(rn f tag)(rn f(s 0))(rn f(s 1))h u _
   ltac:(lift ext mm conditions_rename)tq ltac:(lift ext raw model_rename)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ext scope)
   ltac:(lift ext edge ArithmeticLiftedPassFunctionality.seen_ren)rd).
 intros K g Q e more mq inc shorter after;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in inc.
 pose proof(more _ rd)as before;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in before.
 change(derives K(read Q(rn g(rn f m))(rn g(rn f(s 0)))e(rn g u)))in after;rewrite !rename_term_comp in after.
 eapply(go K _ Q(rn g u)(rn g count)(rn g h)e(join _ _ _ _ _ ext more)mq inc).
 - pose proof(more _ price)as v;cbn[rename_formula]in v;rewrite rename_term_comp in v;exact v.
 - pose proof(more _ cost)as v;cbn[rename_formula]in v;rewrite ArithmeticStandardReadbackBudget.normal_bound_rename,!rename_term_comp in v;exact v.
 - exact shorter.
 - exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ _ _ inc before).
 - exact after.
Qed.
Lemma run_ren q arg tag i F l m out b s f:rename_formula f(contract(fields q arg tag i)F l m out b s)=
 contract(fields(ren f q)(rn f arg)(rn f tag)(rn f i))(rn f F)(rn f l)(rn f m)(rn f out)(rn f b)(ren f s).
Proof.
 unfold contract,seen,ArithmeticRankedRedexProgram.binder_stamp;cbn[rename_formula].
 rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticCallSyntax.pair_rename,ArithmeticLiftedPassProgram.fact_ren,
 ArithmeticCheckerFacts.fact_rename,ArithmeticStampCopyProgram.copied_rename;reflexivity.
Qed.
Definition later G M m t y d target J f (move:mv G J f)(go:residual G M m t y d target):
 residual J(rename_parameters f M)(rn f m)(rn f t)(rn f y)(rn f d)(rename_formula f target).
Proof.
 intros K g Q z j h e more mq inc price cap short before after.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in inc.
 rewrite rename_term_comp in price;repeat rewrite rename_term_comp in cap;repeat rewrite rename_term_comp in before;repeat rewrite rename_term_comp in after.
 exact(go K _ Q z j h e(join _ _ _ _ _ move more)mq inc price cap short before after).
Defined.

(** The registered offset path constructs the six-coordinate certificate.
    Its destination bounds pay for the actual operand and depth. *)
Theorem at_prefix G P M p q n x mark B a L H m t tag F l out label i s j d z target
 (mp:derives G(conditions P))(mm:derives G(conditions M))(entry:derives G(read P n x d z))
 (seed:ArithmeticDevelopedInsertionModels.packet G n x B a L H j)
 (src:ArithmeticDevelopedOffsetInduction.bounds G p n x mark)(dst:ArithmeticDevelopedOffsetInduction.bounds G p m t tag)
 (track:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key n x mark)(ArithmeticFusedOccurrenceCopyTree.key m t tag)))
 (fund:derives G(ArithmeticDevelopedComponentChecker.price M(ArithmeticUniformStampObservers.rank_size p)))
 (dm:derives G(Le d(ArithmeticUniformStampObservers.rank_size p)))
 (tab:derives G(tables q))(raw:derives G(model(q 3)(q 2)(Succ(q 3))))
 (run:derives G(contract(fields q t tag i)F l m out label s))(go:residual G M m t(s 0)d target):derives G target.
Proof.
 eapply(ArithmeticDevelopedCallerPrefix.tracked G p n x mark m t tag B a L H j target seed src dst track).
 intros J f C b U V move packet path;rewrite ArithmeticDevelopedClassifierOffsets.vertex_ren in path.
 pose proof(move _ tab)as tq;unfold tables in tq;rewrite ArithmeticLiftedPassProgram.model_ren in tq.
 destruct dst as [[depth arg] stamp].
 eapply(at_run J(rename_parameters f P)(rename_parameters f M)(ren f q)(rn f n)(rn f x)(rn f B)(rn f a)(rn f L)(rn f H)
   (rn f m)(rn f t)C b U V(rn f j)(rn f tag)(rn f F)(rn f l)(rn f out)(rn f label)(rn f i)(ren f s)(rn f d)(rn f z)
   (rn f(ArithmeticUniformStampObservers.rank_size p))_
   ltac:(lift move mp conditions_rename)ltac:(lift move mm conditions_rename)path ltac:(lift move entry ArithmeticTypedSourcePackets.read_rename)
   ltac:(lift move fund ArithmeticDevelopedComponentChecker.price_ren)(move _ depth)(move _ arg)(move _ dm)packet tq
   ltac:(lift move raw model_rename)ltac:(lift move run run_ren)(later _ _ _ _ _ _ _ _ _ move go)).
Qed.
End ArithmeticDevelopedPhysicalOperand.
Print Assumptions ArithmeticDevelopedPhysicalOperand.at_run.
Print Assumptions ArithmeticDevelopedPhysicalOperand.at_prefix.
