(** The grade of a registered application is carried by the first field
    of its stamp. Copying children and shifting the resulting application
    preserve that field even when the subsequent sweep produces a lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDigitBounds ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedLambdaComparison ArithmeticHereditaryNormalSetup
 ArithmeticDevelopedPhysicalApplicationOrigin ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction
 ArithmeticDevelopedApplicationOrigin ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks ArithmeticDevelopedFiringDecrease
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedApplication ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkTable
 ArithmeticDevelopedLexicalSpineBudget ArithmeticDevelopedInertPath ArithmeticDevelopedStampedBudget ArithmeticDevelopedFiringBudget
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedCopiedSpineGrade ArithmeticFusedSelectedSpineSyntax ArithmeticRankedGradeFunctionality
 ArithmeticLiftedPassEdges ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopySweep ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticUniformSweepProvenance ArithmeticRankedOccurrenceInduction ArithmeticDevelopedPrefixedSpineFrame ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticLiftedPassStorage
 ArithmeticLiftedPassRows ArithmeticLiftedPassConstructors ArithmeticDevelopedLowerSortReturn ArithmeticDevelopedFrameBetaQueries
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetSubstitutionSetup ArithmeticFusedPathDeclarationProductRanks.
Module ArithmeticDevelopedPhysicalOperatorGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation head:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation settings:=ArithmeticDevelopedFiringBudget.settings.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation seen:=ArithmeticLiftedPassRows.edge.
Local Abbreviation cap:=ArithmeticFusedCopiedSpineGrade.carrier. Local Abbreviation bound:=ArithmeticFusedOccurrenceCopySpineDemand.carrier.
Lemma label_grade G q d n t l g h grade left right (model0:derives G(model q))(row:derives G(rank q d n t l g h))
 (head0:derives G(head false t))(mark:derives G(Eq l(tag grade left right))):derives G(Eq grade g).
Proof.
 eapply(ArithmeticDevelopedApplicationOrigin.open_app G t _ head0);intros J f fn x move eq0.
 pose(s:=fun i=>match i with 2=>fn|3=>x|4=>rn f left|5=>rn f right|10=>rn f grade|_=>Zero end).
 eapply(ArithmeticRankedGradeFunctionality.against J(rr f q)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)(ArithmeticRankedRedexProgram.Application false)s).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ move model0).
 - unfold rank in row|-*;lift move row ArithmeticRankedRedexProgram.fact_rename.
 - apply symmetry;exact eq0.
 - apply symmetry;pose proof(move _ mark)as eq1;cbn[rename_formula]in eq1;rewrite ArithmeticDevelopedPrefixedSpineFrame.tag_ren in eq1;exact eq1.
Qed.
Section Registered.
Context {G X Z P w I U D V C oh th} (auth:derives G(grant X Z P w I U D V C oh th)).
Theorem at_input (a:fs) fn x T l u b g h p n physical mark d price flag
 (node:derives G(reg X Z P w a(app fn x)l u b T g h))(mp:derives G(bank p))
 (prefix:track G p(a 4)u b n physical mark)(row:derives G(rank(pars p)d n physical mark price flag)):
 derives G(Eq g price).
Proof.
 pose(tab0:=and_left _ _ _ (and_right _ _ _ node));pose(pos:=and_right _ _ _ (and_left _ _ _ node)).
 assert(tabs:derives G(ArithmeticDevelopedSourceChecks.models X w))by field auth.
 pose(visible:=ArithmeticDevelopedPhysicalApplicationOrigin.visible_app G X Z P w I U D V C oh th a fn x T l u b g h p n physical mark auth node mp prefix).
 destruct prefix as [[first last]past];pose(same:=ArithmeticDevelopedOffsetInduction.same_label _ _ _ _ _ _ _ _ first last past).
 eapply(ArithmeticFusedOccurrenceCopySpineFrame.read G X Z(a 0)(a 1)(box w)(a 3)(a 5)(w 6)fn x T l u b _);
 [field auth|field tabs|exact tab0|exact(and_right _ _ _ (and_right _ _ _ pos))|].
 intros J f o uf ux bl br move original _ copied fr.
 pose proof(move _ node)as old;unfold reg in old;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren,ArithmeticBinaryConstructors.binary_rename in old.
 pose proof(move _ mp)as machine;rewrite ArithmeticUniformStampObservers.models_ren in machine.
 assert(origmodel:derives J(model(src(rx f X))))by(exact(ArithmeticRankedOccurrenceInduction.lift_model G(src X) J f move(and_left _ _ _ tabs))).
 pose(bare:=ArithmeticFusedOccurrenceCopyHead.shape_at J false(app(rn f fn)(rn f x))(rn f fn)(rn f x)(eq_reflexivity _ _)).
 pose(init:=label_grade J(src(rx f X))Zero(rn f(a 0))(app(rn f fn)(rn f x))(rn f l)(rn f g)(rn f h)(o 5)(o 10)(o 12)origmodel ltac:(field(and_right _ _ _ old))bare original).
 apply transitivity with(o 5);[apply symmetry;exact init|].
 eapply(label_grade J(pars(rr f p))(rn f d)(rn f n)(rn f physical)(rn f mark)(rn f price)(rn f flag)(o 5)bl br).
 - field machine.
 - unfold rank in row|-*;lift move row ArithmeticRankedRedexProgram.fact_rename.
 - lift move visible ArithmeticFusedOccurrenceCopyHead.shape_ren.
 - eapply transitivity;[exact(move _ same)|exact copied].
Qed.
Theorem budget (a:fs) t T l u b g h p q n physical mark y lab
 (node:derives G(reg X Z P w a t l u b T g h))(prefix:track G p(a 4)u b n physical mark)
 (store:derives G(ready p q))(actual:derives G(seen p n physical mark y lab))
 (application:derives G(head false t))(lambda:derives G(head true y)):derives G(Le g(w 7)).
Proof.
 pose(e:=settings X Z w p a). pose(src0:=and_right _ _ _ node);pose(pos:=and_right _ _ _ (and_left _ _ _ node)).
 assert(tabs:derives G(ArithmeticDevelopedSourceChecks.models X w))by field auth.
 pose(paid:=ArithmeticDevelopedLexicalSpineBudget.through G X e t T l u b ltac:(field auth)(and_left _ _ _ tabs)
 (and_left _ _ _ (and_right _ _ _ tabs))ltac:(field auth)(and_right _ _ _ (and_right _ _ _ tabs))application
 (and_left _ _ _ src0)(and_right _ _ _ (and_right _ _ _ pos))(and_left _ _ _ (and_right _ _ _ pos))).
 destruct prefix as [[first last]past].
 pose(no:=ArithmeticDevelopedInertPath.excludes G p q(cap e)(a 4)u b n physical mark y lab store(ArithmeticDigitBounds.extend_left G(w 8)(bound p))
 first last(ArithmeticDevelopedOffsetPrefix.forget _ _ _ _ past)actual lambda).
 eapply or_elim;[exact paid|apply false_elim;eapply imp_elim;[apply under;exact no|apply here]|].
 eapply(ArithmeticDevelopedStampedBudget.app_label _ (src X)Zero(a 0)t l g h(w 7));
 [apply under;exact(and_left _ _ _ tabs)|apply under;field src0|apply under;exact application|apply here].
Qed.
End Registered.
(** A beta whose left source was an application can reuse the induction
    at the original substitution grade, including for its actual body rank. *)
Theorem at_firing G X Z P w I U D V C oh th (a:fs) fn x T l u b g h R0 Pol p q d kind s r F
 (base:=ArithmeticFusedOccurrenceCopyPolicy.observed R0 Pol)(n:=s 1)
 (auth:derives G(grant X Z P w I U D V C oh th))(node:derives G(reg X Z P w a(app fn x)l u b T g h))
 (prefix:track G p(a 4)u b n(s 2)(s 4))
 (site:ArithmeticUniformSweepSite.site G base p q d(ArithmeticRankedRedexProgram.Application kind)s(r 9))
 (rec:derives G(ArithmeticUniformSweepProvenance.call base p d kind s r))
 (frame:ArithmeticUniformSweepBetaSource.frame G p kind s d r F):
 derives G(And(Eq g(s 6))(And(Le(s 6)(w 7))(And(Le(Succ(r 14))(w 7))(Le(s 10)(w 7))))).
Proof.
 pose(mp:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 site)).
 pose(store:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled site)).
 pose(call:=ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ rec).
 pose(grade0:=at_input auth a fn x T l u b g h p n(s 2)(s 4)(s 0)(s 6)_ node mp prefix(fst(ArithmeticUniformSweepSite.checked site))).
 pose(small:=budget auth a(app fn x)T l u b g h p q n(s 2)(s 4)(binary TLam(r 2)(r 3))(r 4)node prefix store(and_left _ _ _ call)
 (ArithmeticFusedOccurrenceCopyHead.shape_at G false _ fn x(eq_reflexivity _ _))(ArithmeticFusedOccurrenceCopyHead.shape_at G true _ (r 2)(r 3)(eq_reflexivity _ _))).
 pose(limit:=ArithmeticOrderDeductions.left_equality G _ _ _ grade0 small).
 pose(binder:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ frame).
 pose(tests:=ArithmeticUniformSweepSite.clauses site).
 apply and_intro;[exact grade0|apply and_intro;[exact limit|apply and_intro; eapply ArithmeticOrderDeductions.transitive;[field binder|exact limit|field tests|exact limit]]].
Qed.
End ArithmeticDevelopedPhysicalOperatorGrade.
Print Assumptions ArithmeticDevelopedPhysicalOperatorGrade.at_firing.
