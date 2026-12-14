(** Eliminate the bounded origin at the actual registered firing. Its
    original domain grade is strictly below the original operand grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTreeCodes ArithmeticTypedProductGrades ArithmeticSelectedStampWitness
 ArithmeticSelectedStampProgram ArithmeticRankStampWitness ArithmeticOccurrenceCopyDescent ArithmeticOffsetSubstitutionSetup ArithmeticHereditaryNormalSetup
 ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticLiftedPassStorage ArithmeticLiftedPassRows
 ArithmeticLiftedPassInvariant ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedTypedMarkQuery
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathStart ArithmeticFusedPathDeclarationVariableLaw
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedSelectedOperandLookup
 ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceDecode ArithmeticDevelopedPathInvariant ArithmeticDevelopedFiringApplication
 ArithmeticDevelopedFiringOrigin ArithmeticDevelopedFiringBudget ArithmeticUniformSweepSite ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins ArithmeticRankedRedexProgram ArithmeticDevelopedRigidReturn ArithmeticDevelopedFilteredDeadline ArithmeticDevelopedRegisteredPrices ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply.
Module ArithmeticDevelopedFiringDecrease.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point. Local Abbreviation rooted:=ArithmeticDevelopedFiringOrigin.rooted.
Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation prices:=ArithmeticTypedProductGrades.bounds.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation permitted:=ArithmeticDevelopedSourcePolicy.permission. Local Abbreviation rho:=ArithmeticFusedSelectedQueryPolicy.env.
Definition grade p (w:nat->term):=st(rho p)(w 7).
Lemma models_ren X w f:rename_formula f(ArithmeticDevelopedSourceChecks.models X w)=ArithmeticDevelopedSourceChecks.models(rx f X)(ren f w).
Proof. unfold ArithmeticDevelopedSourceChecks.models;cbn[rename_formula];rewrite ArithmeticRankStampWitness.graph_ren,ArithmeticSelectedStampProgram.model_rename,ArithmeticOccurrenceCopyDescent.models_ren;reflexivity. Qed.
Lemma facts_ren X Z P w Q U D V T oh th f:rename_formula f(facts X Z P w Q U D V T oh th)=facts(rx f X)(rn f Z)(rp f P)(ren f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th).
Proof.
 unfold facts;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationVariableLaw.law_ren,ArithmeticHereditaryNormalSetup.conditions_rename,ArithmeticFusedSelectedPathStart.funded_ren,models_ren,
 ArithmeticFusedSelectedPath.model_ren,ArithmeticFusedSelectedPathStart.width_ren,ArithmeticFusedSelectedIndexedTable.book_ren,ArithmeticFusedSelectedTypedMarkQuery.book_ren,
 ArithmeticFusedSelectedTypedMarkTable.model_ren,!ArithmeticFusedSelectedTypedMarkWitness.signed_ren;reflexivity.
Qed.
Lemma opened G X Z P w Q U D V T oh th p q n t l u a i j
 (allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(rooted X Z P w p(code n t l)i j))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u)):
 derives G(prices i j(w 7)).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 18(width X w));[|exact hit];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticTypedProductGrades.bounds_rename.
 match goal with |-derives (?H::?J) _=>pose(f:=fun k=>18+k);pose(m:=ArithmeticSourceModelWitnesses.under_block 18 G(width X w)H);pose(K:=H::J);pose proof(here J H)as h end.
 assert(hit0:derives K (point(rx f X)(rn f Z)(rp f P)(ren f w)(ren f p)(code(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)Var)).
 { rewrite <-ArithmeticFusedOccurrenceCopyTree.key_ren;exact h. }
 eapply and_right; eapply(ArithmeticDevelopedFiringBudget.at_origin _ (rx f X)(rn f Z)(rp f P)(ren f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(ren f p)(ren f q)Var
 (rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f i)(rn f j)).
 - lift m allow facts_ren.
 - exact hit0.
 - lift m mp ArithmeticUniformStampObservers.models_ren.
 - lift m r ArithmeticLiftedPassStorage.ready_ren.
 - lift m op ArithmeticLiftedPassInvariant.graph_ren.
 - exact(ArithmeticDevelopedFiringApplication.lift_bounds _ _ _ _ _ _ _ m b).
 - lift m app0 ArithmeticFusedOccurrenceCopyHead.shape_ren.
 - pose proof(m _ non)as z;unfold Not in z;cbn[rename_formula]in z;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in z;exact z.
 - lift m lam ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.
Theorem at_return G X Z P w base Q U D V T oh th p q d n t l u a g h i j
 (allow:derives G(ArithmeticUniformSweepSite.allowed(permitted X Z P w base Q U D V T oh th)p q))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (row:derives G(ArithmeticRankedRedexCases.entry(pars p)d n t l g h))(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p n t l i j)):
 derives G(prices i j(grade p w)).
Proof.
 pose(f:=rho p). pose(where0:=ArithmeticDevelopedFiringOrigin.at_return G X Z P w base Q U D V T oh th p q d n t l u a g h i j allow r op row non lam ask).
 pose(full:=ArithmeticDevelopedSourceDecode.at_site G X Z P w base Q U D V T oh th p q allow).
 pose(field:=ArithmeticRankedCompactRows.field G(pars p)d n t l g h).
 refine(opened G(sx f X)(st f Z)(sp f P)(sub f w)(st f Q)(st f U)(st f D)(st f V)(st f T)(st f oh)(st f th)p q n t l u a i j
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ full)))where0 mp r op _ app0 non lam).
 repeat split;first[exact(field 1 row)|exact(field 2 row)|exact(field 3 row)].
Qed.
Local Abbreviation asked:=(ArithmeticDevelopedFilteredDeadline.grant seed).
Local Abbreviation seen:=(ArithmeticFusedOccurrenceCopyDeep.observed ArithmeticFusedSelectedOrigins.motive(fixed asked)).
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Theorem at_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j
 (allow:derives G(ArithmeticUniformSweepSite.allowed(permitted X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(V0:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (query:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j)):
 derives G(prices i j(grade p w)).
Proof.
 pose(edge:=ArithmeticDevelopedRegisteredPrices.registered G asked p q d old s r L C a h S E V0 F cp N).
 pose(ready:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose(parent:=and_left _ _ _ (ArithmeticUniformSweepSite.parent S)).
 eapply(at_return G X Z P w base Q U D V T oh th p q _ (s 1)(app s)(label s)(r 9)a _ _ i j allow
 (and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 S))ready edge parent).
 - eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply eq_reflexivity.
 - exact(ArithmeticDevelopedRigidReturn.not_lambda G TApp(ArithmeticTreeCodes.pair_term(s 2)(s 3))(app s)ltac:(discriminate)(eq_reflexivity _ _)).
 - exact lambda.
 - exact query.
Qed.
End ArithmeticDevelopedFiringDecrease.
Print Assumptions ArithmeticDevelopedFiringDecrease.at_return.
Print Assumptions ArithmeticDevelopedFiringDecrease.at_site.
