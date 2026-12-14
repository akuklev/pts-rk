(** Price every nonapplication child which returns a lambda at root depth.
    Its registered declaration and the charged classifier computation determine
    both numeric grades, in the actual pass and at the original clock. *)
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
Module ArithmeticDevelopedRegisteredLeafClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation cfg:=ArithmeticHereditaryNormalSetup.conditions.
Local Abbreviation sig0:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation prices:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation register:=ArithmeticFusedSelectedIndexedQuery.contents.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation edge:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation iv:=ArithmeticDevelopedRegisteredOperandCopy.at_grant.
Local Ltac part H := ea_project H.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation srt:=(unary TSort). Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rm:=ArithmeticHereditaryNormalSetup.rename_parameters.
Lemma at_product G X K F ST SR budget v r tick n k E D u U cb z script L H Y a i b j target
 (Q:=obs X)(M:=dst F ST SR)(res:sup G Q K M F ST SR budget v r)(paid:derives G(stamp Q K M F v r tick))(fit:derives G(Le tick(ord Q)))
 (place:derives G(scene Q F v r n k E D u))(orig:derives G(occ Q tick(Succ n)E U(srt cb)))(normal:derives G(norm M(Succ n)U))
 (product:derives G(prod U))(actual:derives G(row K n k u U z script(pi L H)))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (after:derives G(prices Y n D L H a i b j))
 (go:forall J f A B ca db,mv G J f->derives J(Eq(rn f U)(pi A B))->derives J(prices(obs(rx f X))(Succ(rn f n))(rn f E)A B ca(rn f i)db(rn f j))->derives J(rename_formula f target)):
 derives G target.
Proof.
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G U _ product);intros J f A B more eq.
 eapply(ArithmeticDevelopedCopiedOperandPrices.with_prices J(rx f X)(rm f K)(rf f F)(rn f ST)(rn f SR)(rn f budget)(rn f v)(rr f r)(rn f tick)
  (rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f U)(rn f cb)A B(rn f z)(rn f script)(rn f L)(rn f H)(rm f Y)(rn f a)(rn f i)(rn f b)(rn f j)_
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)ltac:(lift more paid ArithmeticFusedOperandStamp.row_ren)(more _ fit)
  ltac:(lift more place ArithmeticFusedOperandScene.scene_ren)).
 - pose proof(more _ orig)as h;rewrite ArithmeticFusedPathDeclarationApplicationSource.occurrence_ren,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - lift more normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - exact eq.
 - pose proof(more _ actual)as h;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - lift more after ArithmeticRankedLookupInterfaces.grades_ren.
 - intros I g ca db ext grd;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof(ext _ eq)as decl;cbn[rename_formula]in decl;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in decl.
   rewrite ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in grd.
   exact(go I(fun z=>g(f z))(rn g A)(rn g B)ca db(ArithmeticSourceStageSelection.compose _ _ _ _ _ more ext)decl grd).
Qed.
Theorem at_clock G X Z P w Q U0 D V C oh th (s:fs) p n t U l u m g h raw label q y c Aout Bout
 K F ST SR budget v r tick k D0 u0 cb z script L H Y a i b j
 (P0:=obs X)(M:=dst F ST SR)
 (auth:derives G(grant X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (reg:derives G(register X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)t l u m U g h))
 (first:bd G p(s 4)u m)(last:bd G p n raw label)(past:derives G(path p(key(s 4)u m)(key n raw label)))
 (nonapp:derives G(Not(shape false t)))(tables:derives G(grid q))(seen:derives G(edge q n raw label y c))(fired:derives G(Eq y(lam Aout Bout)))
 (syntax:derives G(ArithmeticCheckerFacts.model(q 3)(q 2)(Succ(q 3))))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))
 (link:derives G(ArithmeticDevelopedDeclarationLink.declared(obs X)(w 3)(w 4)(w 1)V))
 (res:sup G P0 K M F ST SR budget v r)(paid:derives G(stamp P0 K M F v r tick))(fit:derives G(Le tick(ord P0)))
 (place:derives G(scene P0 F v r n k(s 1)D0 u0))(orig:derives G(occ P0 tick(Succ n)(s 1)U(srt cb)))(normal:derives G(norm M(Succ n)U))
 (actual:derives G(row K n k u0 U z script(pi L H)))(my:derives G(ArithmeticTypedSourceTransfer.models Y))(after:derives G(prices Y n D0 L H a i b j))
 (machine:derives G(ArithmeticUniformStampObservers.models p))(pass:derives G(keeps p n raw label y c)):derives G(rd(pars p)n y c i j).
Proof.
 pose(product:=ArithmeticDevelopedRegisteredLeaf.classifier G X Z P w Q U0 D V C oh th s p n t U l u m g h raw label q y c Aout Bout
  auth level reg first last past nonapp tables seen fired syntax ready root link).
 assert(funding:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by part auth.
 pose(position:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p s t U l u m g h n raw label(and_left _ _ _ funding)level reg first last past).
 pose(depth:=transitivity _ _ _ _ (and_left _ _ _ position)(transitivity _ _ _ _ root(successor _ _ _ (symmetry _ _ _ level)))).
 eapply(at_product G X K F ST SR budget v r tick n k(s 1)D0 u0 U cb z script L H Y a i b j _ res paid fit place orig normal product actual my after).
 intros J f A B ca db more form grd;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(Y1:=rx f X);pose(s1:=rr f s);pose(p1:=rr f p);pose(q1:=rr f q).
 assert(d0:derives J(Eq(Succ(rn f n))(s1 0)))by(exact(symmetry _ _ _ (more _ depth))).
 assert(gr:derives J(prices(obs Y1)(s1 0)(s1 1)A B ca(rn f i)db(rn f j))).
 { apply and_intro;apply and_intro.
   - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ grd))];eqs.
   - exact(and_right _ _ _ (and_left _ _ _ grd)).
   - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ grd))];repeat first[split|apply eq_reflexivity|apply successor;exact d0|exact tt].
   - exact(and_right _ _ _ (and_right _ _ _ grd)). }
 eapply(ArithmeticDevelopedRegisteredLeaf.at_prices J Y1(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U0)(rn f D)(rn f V)(rn f C)(rn f oh)(rn f th)
  s1 p1(rn f n)(rn f t)(rn f U)(rn f l)(rn f u)(rn f m)(rn f g)(rn f h)(rn f raw)(rn f label)q1(rn f y)(rn f c)(rn f Aout)(rn f Bout)A B ca(rn f i)db(rn f j)).
 - lift more auth ArithmeticDevelopedFiringDecrease.facts_ren.
 - exact(more _ level).
 - lift more reg ArithmeticFusedSelectedIndexedQuery.contents_ren.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more first).
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more last).
 - pose proof(more _ past)as hist;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in hist;exact hist.
 - pose proof(more _ nonapp)as leaf0;unfold Not in leaf0;cbn[rename_formula]in leaf0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in leaf0;exact leaf0.
 - pose proof(more _ tables)as ts;unfold grid in ts;rewrite ArithmeticLiftedPassProgram.model_ren in ts;exact ts.
 - lift more seen ArithmeticLiftedPassFunctionality.seen_ren.
 - pose proof(more _ fired)as last0;cbn[rename_formula]in last0;rewrite ArithmeticBinaryConstructors.binary_rename in last0;exact last0.
 - lift more machine ArithmeticUniformStampObservers.models_ren.
 - lift more pass ArithmeticFusedOccurrenceCopySweepCode.keeps_ren.
 - exact form.
 - exact gr.
 - lift more syntax ArithmeticCheckerFacts.model_rename.
Qed.
End ArithmeticDevelopedRegisteredLeafClock.
Print Assumptions ArithmeticDevelopedRegisteredLeafClock.at_clock.
