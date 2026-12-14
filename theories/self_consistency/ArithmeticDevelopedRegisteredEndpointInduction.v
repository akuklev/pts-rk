(** Bind both price queries in the same source induction. Each recursive child supplies its original and substituted classifier interfaces. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSourceModelWitnesses
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticOccurrenceRouteAlternatives
 ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticSelectedLambdaComparison
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticLiftedPassConstructors ArithmeticOccurrenceCopyDescent ArithmeticDevelopedSourcePolicy
 ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkWitness ArithmeticLiftedPassFunctionality ArithmeticDevelopedNormalArgument ArithmeticProjectedRawInput ArithmeticHereditaryNormalSyntax ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSelectedStampLeaves ArithmeticDevelopedDeclarationLink ArithmeticDevelopedSelectedLeafClassifier ArithmeticTreeDeductions
 ArithmeticDevelopedRootOperand ArithmeticDevelopedOperandHeadCases ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedSelectedLeafPrices
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedPathStart.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedCopiedOperandPrices ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedOperandStamp ArithmeticTypingRowDescent ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetRoot
 ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticArgumentPruning ArithmeticDevelopedFiringDecrease ArithmeticDevelopedOffsetContractum
 ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredLeafClock ArithmeticDevelopedRegisteredCallerGrades ArithmeticDevelopedDeclaredComponentGrades
 ArithmeticOriginalApplicationOccurrences ArithmeticOrderDeductions ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticRankedRedexProgram ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedRegisteredBeta ArithmeticUniformContractumSupply
 ArithmeticDevelopedSelectedOperandIdentity ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticLiftedPassStorage ArithmeticFusedSymbolicRecursiveTyping.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredCallerLeaf ArithmeticDevelopedEndpointPriceQuery ArithmeticTreeCodes.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedEndpointLeaf ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedRegisteredPriceInduction ArithmeticDevelopedRegisteredInduction ArithmeticDevelopedRegisteredChildren ArithmeticRankedOccurrenceInduction ArithmeticDevelopedSpineSweepDemand ArithmeticDevelopedPrefixDemand ArithmeticFusedSelectedQueryPolicy ArithmeticParallelPassObservation ArithmeticClauseRenaming.
Module ArithmeticDevelopedRegisteredEndpointInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. 
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. 

Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. 

Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. 
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation edge:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.

Local Ltac part H := ea_project H.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. 
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. 
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rm:=ArithmeticHereditaryNormalSetup.rename_parameters.

Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin. 
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.

Local Abbreviation core R P:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked
 (ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate P)R)R)).
Local Abbreviation result:=ArithmeticDevelopedSpineSweepDemand.result.
Local Abbreviation config:=ArithmeticDevelopedRegisteredInduction.config. Local Abbreviation wire:=ArithmeticFusedSelectedQueryPolicy.wire.
Local Abbreviation entry:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation source_query:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation endpoint_query:=ArithmeticDevelopedEndpointPriceQuery.query.
Local Abbreviation source_motive:=ArithmeticDevelopedSweepPriceQuery.motive. Local Abbreviation endpoint_motive:=ArithmeticDevelopedEndpointPriceQuery.motive.
Definition together (A B:ArithmeticRankedOccurrenceInduction.motive):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e d n t l g h=>And(test A e d n t l g h)(test B e d n t l g h))_ _ _ _).
 - intros;apply bounded_and;apply ArithmeticRankedOccurrenceInduction.test_bounded.
 - intros;f_equal;apply ArithmeticRankedOccurrenceInduction.test_ext;assumption.
 - intros;cbn[rename_formula];rewrite !ArithmeticRankedOccurrenceInduction.test_rename;reflexivity.
 - intros;cbn[subst_formula];rewrite !ArithmeticRankedOccurrenceInduction.test_subst;reflexivity.
Defined.
Definition queries X K Y (s:fs) D p n k u:=together(source_motive(obs X)(s 0)(s 1)p n)(endpoint_motive(obs X)K Y(s 1)D p n k u).
Lemma evaluated X K Y s D p n k u e f t T l F L y b(eq:forall j,env e j=Var(f j)):
 result(queries X K Y s D p n k u)e t T l F L y b=
 And(source_query(obs(rx f X))(rn f(s 0))(rn f(s 1))(rr f p)(rn f n)T F L(pair y b))
 (endpoint_query(obs(rx f X))(rm f K)(rm f Y)(rn f(s 1))(rn f D)(rr f p)(rn f n)(rn f k)(rn f u)T F L(pair y b)).
Proof.
 exact(f_equal2 And (ArithmeticDevelopedSweepPriceQuery.evaluated _ _ _ _ _ _ f t T l F L y b eq)
  (ArithmeticDevelopedEndpointPriceQuery.evaluated _ _ _ _ _ _ _ _ _ _ f t T l F L y b eq)).
Qed.
Theorem leaves G X Z P w Q U0 D V C oh th (s:fs) p q n K F ST SR budget v r k D0 u0 Y
 (N:=obs X)(M:=dst F ST SR)(R:=queries X K Y s D0 p n k u0)
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (machine:derives G(ArithmeticUniformStampObservers.models p))(store:derives G(ArithmeticLiftedPassStorage.ready p q))(syntax:derives G(ArithmeticParallelPassObservation.frame q))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (link:derives G(ArithmeticDevelopedDeclarationLink.declared N(w 3)(w 4)(w 1)V))
 (res:sup G N K M F ST SR budget v r)(paid:derives G(stamp N K M F v r(ord N)))
 (place:derives G(scene N F v r n k(s 1)D0 u0))(my:derives G(ArithmeticTypedSourceTransfer.models Y)):
 ArithmeticDevelopedRegisteredInduction.leaf G R X Z P w s(config X Z w p s n).
Proof.
 apply ArithmeticDevelopedRegisteredPriceInduction.leaf_from.
 intros I g z t T l u a grade flag B L y b more vars reg start stop hist na physical.
 unfold R;rewrite(evaluated _ _ _ _ _ _ _ _ _ _ g _ _ _ _ _ _ _ vars).
 pose proof(more _ auth)as granted;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in granted.
 pose(q0:=rr g(ArithmeticLiftedPassStorage.fields p));pose(tab:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 assert(tables:derives I(grid q0))by(unfold grid in tab;lift more tab ArithmeticLiftedPassProgram.model_ren).
 pose(raw:=ArithmeticDevelopedRegisteredBeta.raw_table _ _ _ store syntax).
 assert(model0:derives I(ArithmeticCheckerFacts.model(q0 3)(q0 2)(Succ(q0 3))))by(lift more raw ArithmeticCheckerFacts.model_rename).
 assert(bank:derives I(ArithmeticUniformStampObservers.models(rr g p)))by(lift more machine ArithmeticUniformStampObservers.models_ren).
 apply and_intro.
 - exact(ArithmeticDevelopedRegisteredPriceInduction.at_sweep I(rx g X)(rn g Z)(rp g P)(rr g w)(rn g Q)(rn g U0)(rn g D)(rn g V)(rn g C)(rn g oh)(rn g th)
   (rr g s)(rr g p)(rn g n)t T l u a grade flag B L q0 y b granted(more _ level)reg start stop hist na tables physical model0 bank).
 - eapply(ArithmeticDevelopedEndpointLeaf.at_sweep I(rx g X)(rn g Z)(rp g P)(rr g w)(rn g Q)(rn g U0)(rn g D)(rn g V)(rn g C)(rn g oh)(rn g th)
    (rr g s)(rr g p)(rn g n)t T l u a grade flag B L q0 y b (rm g K)(rf g F)(rn g ST)(rn g SR)(rn g budget)(rn g v)(rr g r)(rn g k)(rn g D0)(rn g u0)(rm g Y)
    granted(more _ level)reg start stop hist na tables physical model0 bank).
   + lift more ready ArithmeticSelectedStampLeaves.ready_ren.
   + exact(more _ root).
   + lift more link ArithmeticDevelopedDeclarationLink.declared_ren.
   + exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
   + lift more paid ArithmeticFusedOperandStamp.row_ren.
   + lift more place ArithmeticFusedOperandScene.scene_ren.
   + lift more my ArithmeticTypedSourceTransfer.models_rename.
Qed.
Theorem at_entry G X Z P w Q U0 D V C oh th (s:fs) p q n K F ST SR budget v r k D0 u0 Y
 t T l u a g h raw lab y b (N:=obs X)(M:=dst F ST SR)(R:=queries X K Y s D0 p n k u0)(e:=config X Z w p s n)
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))(reg:derives G(entry X Z P w s t l u a T g h))
 (hd:derives G(shape false t))(mp:derives G(ArithmeticUniformStampObservers.models p))(store:derives G(ArithmeticLiftedPassStorage.ready p q))(syntax:derives G(ArithmeticParallelPassObservation.frame q))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))(link:derives G(ArithmeticDevelopedDeclarationLink.declared N(w 3)(w 4)(w 1)V))
 (res:sup G N K M F ST SR budget v r)(paid:derives G(stamp N K M F v r(ord N)))(place:derives G(scene N F v r n k(s 1)D0 u0))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (start:bd G p(s 4)u a)(stop:bd G p n raw lab)(past:derives G(ArithmeticDevelopedPrefixDemand.path(wire e)u a raw lab))
 (physical:derives G(ArithmeticDevelopedSpineSweepDemand.edge(wire e)raw lab y b))(apps:ArithmeticDevelopedRegisteredInduction.algebra G R X Z P w s e):
 derives G(And(source_query N(s 0)(s 1)p n T raw lab(pair y b))(endpoint_query N K Y(s 1)D0 p n k u0 T raw lab(pair y b))).
Proof.
 pose(base:=leaves G X Z P w Q U0 D V C oh th s p q n K F ST SR budget v r k D0 u0 Y auth level mp store syntax ready root link res paid place my).
 pose(out:=ArithmeticDevelopedRegisteredInduction.at_entry G X Z P w Q U0 D V C oh th s p q n t T l u a g h raw lab y b R
  auth reg hd mp store start stop past physical base apps).
 unfold R in out;rewrite(evaluated _ _ _ _ _ _ _ _ _ _ (fun i=>i) _ _ _ _ _ _ _ (ArithmeticFusedSelectedQueryPolicy.own_variable e))in out.
 assert(pm:forall P,rm(fun j=>j)P=P)by(intro P0;unfold rm;transitivity(ArithmeticHereditaryNormalSetup.map_parameters(fun t=>t)P0);[apply ArithmeticHereditaryNormalSetup.map_parameters_ext,ArithmeticClauseRenaming.term_identity|apply ArithmeticHereditaryNormalSetup.map_parameters_identity]).
 change(obs(rx(fun i=>i)X))with(rm(fun i=>i)N)in out;rewrite !pm,!ArithmeticClauseRenaming.term_identity in out.
 rewrite(ArithmeticDevelopedSweepPriceQuery.query_ext _ _ _ _ p _ _ _ _ _ (fun j=>ArithmeticClauseRenaming.term_identity(p j))),
 (ArithmeticDevelopedEndpointPriceQuery.query_ext _ _ _ _ _ _ p _ _ _ _ _ _ _ (fun j=>ArithmeticClauseRenaming.term_identity(p j)))in out;exact out.
Qed.
End ArithmeticDevelopedRegisteredEndpointInduction.
Print Assumptions ArithmeticDevelopedRegisteredEndpointInduction.at_entry.
