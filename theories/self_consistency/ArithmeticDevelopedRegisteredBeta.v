(** Recover the caller and its synchronized classifier history from the
    actual registered source query at an application-to-lambda return. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ArithmeticTreeCodes ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins ArithmeticDevelopedFilteredDeadline ArithmeticDevelopedRegisteredPrices ArithmeticUniformSweepProvenance ArithmeticRankedRedexProgram ArithmeticDevelopedRigidReturn ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerFacts
 ArithmeticHornModelSubstitution ArithmeticParallelPassObservation ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticInductionSyntax
 ArithmeticDevelopedFormedBeta ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceDecode ArithmeticDevelopedFiringOrigin ArithmeticDevelopedFiringDecrease
 ArithmeticDevelopedFirstSelectedBeta ArithmeticDevelopedFirstFiring ArithmeticDevelopedPathInvariant ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedFiringApplication
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuerySource
 ArithmeticRankedCompactRows ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepSite
 ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRegisteredBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation pre:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation depth:=ArithmeticDevelopedSourcePolicy.depth.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation edge:=ArithmeticLiftedPassRows.edge. Local Abbreviation fields:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation suffix:=ArithmeticDevelopedFirstFiring.suffix. Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation query:=(ArithmeticFusedOccurrenceCopyRequests.key(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)true).
Lemma raw_table G p q (ok:derives G(ready p q))(fr:derives G(frame q)):derives G(model(fields p 3)(fields p 2)(Succ(fields p 3))).
Proof.
 pose(a:=eq_subst G(q 2)(p 11)(model(Var 0)(shift_term(q 1))(Succ(Var 0)))(and_left _ _ _ ok)).
 pose(b:=eq_subst G(q 1)(p 12)(model(shift_term(p 11))(Var 0)(Succ(shift_term(p 11))))(and_left _ _ _ (and_right _ _ _ ok))).
 unfold inst in a,b;rewrite !ArithmeticHornModelSubstitution.original_model_subst in a,b;cbn[subst_term replace_zero]in a,b;
 rewrite !instantiate_shift_term in a,b;exact(b(a(and_left _ _ _ fr))).
Qed.
Definition use_source G X Z w p (s:nat->term)n t l u a A:=forall J f N F L Y B,mv G J f->bounds J(rr f p)N F L->
 derives J(pre(rr f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(rr f p)N F L Y B)->
 suffix J(rr f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 ArithmeticDevelopedFormedBeta.selected J(rx f X)(rn f Z)(rr f w)(rr f p)(rr f s)(fields(rr f p))N(rename_formula f A).
Lemma at_origin G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (size:derives G(depth w))(allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(bank p))(r:derives G(ready p q))(fr:derives G(frame q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))(go:use_source G X Z w p s n t l u a A):derives G A.
Proof.
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))).
 pose(loc:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ data))).
 eapply(ArithmeticDevelopedFirstSelectedBeta.signed_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small allow hit mp r op b app0 non lam).
 intros J f N F L Y B ext fit pre0 pass tail.
 pose proof(ext _ r)as r0;rewrite ArithmeticLiftedPassStorage.ready_ren in r0.
 eapply(ArithmeticDevelopedFormedBeta.at_prefix J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f p)(rr f s)(fields(rr f p))N(rename_formula f A));
 [lift ext allow ArithmeticDevelopedFiringDecrease.facts_ren|exact(ext _ size)|lift ext loc ArithmeticFusedSelectedIndexedPosition.anchor_ren|
 exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r0)))|exact(raw_table _ _ _ r0 ltac:(lift ext fr ArithmeticParallelPassObservation.frame_rename))|
 exact(go J f N F L Y B ext fit pre0 pass tail)].
Qed.
Definition use_return G X Z P w p n t l u a i j A:=forall J f s,mv G J f->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 use_source J(rx f X)(rn f Z)(rr f w)(rr f p)s(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rename_formula f A).
Definition prepared G X Z P w Q U D V T oh th p q n t l u a i j A:=forall J f s,mv G J f->
 derives J(depth(rr f w))->derives J(grant(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th))->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 derives J(bank(rr f p))->derives J(ready(rr f p)(rr f q))->derives J(frame(rr f q))->derives J(edge(rr f p)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a))->
 bounds J(rr f p)(rn f n)(rn f t)(rn f l)->derives J(shape false(rn f t))->derives J(Not(shape true(rn f t)))->derives J(shape true(rn f u))->derives J(rename_formula f A).
Definition classified G X Z P w Q U D V T oh th p q n t l u a i j A(small:bounded A)
 (go:use_return G X Z P w p n t l u a i j A):prepared G X Z P w Q U D V T oh th p q n t l u a i j A.
Proof.
 intros J f s move size gr hit mp r fr op b app0 non lam.
 exact(at_origin J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f p)(rr f q)s
 (rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f i)(rn f j)(rename_formula f A)(ArithmeticInductionSyntax.rename_bounded A small f)
 size gr hit mp r fr op b app0 non lam(go J f s move hit)).
Qed.
Theorem prepare_return G X Z P w base Q U D V T oh th p q d n t l u a g h i j A (small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q))
 (mp:derives G(bank p))(r:derives G(ready p q))(fr:derives G(frame q))(op:derives G(edge p n t l u a))
 (row:derives G(ArithmeticRankedRedexCases.entry(ArithmeticUniformRankedNodes.pars p)d n t l g h))(app0:derives G(shape false t))
 (non:derives G(Not(shape true t)))(lam:derives G(shape true u))(ask:derives G(query p n t l i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(go:prepared G(sx z X)(st z Z)(sp z P)(ss z w)(st z Q)(st z U)(st z D)(st z V)(st z T)(st z oh)(st z th)p q n t l u a i j A):derives G A.
Proof.
 pose(permission:=ArithmeticDevelopedSourceDecode.depth_at_site G X Z P w base Q U D V T oh th p q allow).
 pose(narrow:=and_right _ _ _ permission).
 pose(origin:=ArithmeticDevelopedFiringOrigin.at_return G X Z P w base Q U D V T oh th p q d n t l u a g h i j narrow r op row non lam ask).
 pose(data:=ArithmeticDevelopedSourceDecode.at_site G X Z P w base Q U D V T oh th p q narrow).
 pose(facts:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 pose(size:=and_left _ _ _ permission).
 pose(fields0:=ArithmeticRankedCompactRows.field G(ArithmeticUniformRankedNodes.pars p)d n t l g h).
 assert(b:bounds G p n t l)by(repeat split;first[exact(fields0 1 row)|exact(fields0 2 row)|exact(fields0 3 row)]).
 pose(X0:=sx z X);pose(P0:=sp z P);pose(w0:=ss z w);pose(Z0:=st z Z).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 18(ArithmeticFusedSelectedQuerySource.width X0 w0));[|exact origin];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(f:=fun k=>18+k);pose(move:=ArithmeticSourceModelWitnesses.under_block 18 G(ArithmeticFusedSelectedQuerySource.width X0 w0)F);pose(J:=F::C);pose(inside:=here C F)end.
 assert(hit:derives J(point(rx f X0)(rn f Z0)(rp f P0)(rr f w0)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)Var))by(rewrite <-ArithmeticFusedOccurrenceCopyTree.key_ren;exact inside).
 eapply(go J f Var move);[exact(move _ size)|lift move facts ArithmeticDevelopedFiringDecrease.facts_ren|exact hit|
 lift move mp ArithmeticUniformStampObservers.models_ren|lift move r ArithmeticLiftedPassStorage.ready_ren|lift move fr ArithmeticParallelPassObservation.frame_rename|
 lift move op ArithmeticLiftedPassInvariant.graph_ren|exact(ArithmeticDevelopedFiringApplication.lift_bounds _ _ _ _ _ _ _ move b)|
 lift move app0 ArithmeticFusedOccurrenceCopyHead.shape_ren| |lift move lam ArithmeticFusedOccurrenceCopyHead.shape_ren].
 pose proof(move _ non)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no;exact no.
Qed.
Theorem at_return G X Z P w base Q U D V T oh th p q d n t l u a g h i j A (small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q))
 (mp:derives G(bank p))(r:derives G(ready p q))(fr:derives G(frame q))(op:derives G(edge p n t l u a))
 (row:derives G(ArithmeticRankedRedexCases.entry(ArithmeticUniformRankedNodes.pars p)d n t l g h))(app0:derives G(shape false t))
 (non:derives G(Not(shape true t)))(lam:derives G(shape true u))(ask:derives G(query p n t l i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(go:use_return G(sx z X)(st z Z)(sp z P)(ss z w)p n t l u a i j A):derives G A.
Proof. eapply(prepare_return G X Z P w base Q U D V T oh th p q d n t l u a g h i j A small allow mp r fr op row app0 non lam ask).
 eapply classified;[exact small|exact go]. Qed.

Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation asked:=(ArithmeticDevelopedFilteredDeadline.grant seed).
Local Abbreviation seen:=(ArithmeticFusedOccurrenceCopyDeep.observed ArithmeticFusedSelectedOrigins.motive(fixed asked)).
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Theorem prepare_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A (small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(V0:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (request0:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(go:prepared G(sx z X)(st z Z)(sp z P)(ss z w)(st z Q)(st z U)(st z D)(st z V)(st z T)(st z oh)(st z th)p q(s 1)(app s)(label s)(r 9)a i j A):derives G A.
Proof.
 pose(edge:=ArithmeticDevelopedRegisteredPrices.registered G asked p q d old s r L C a h S E V0 F cp N).
 pose(ready:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose(parent:=and_left _ _ _ (ArithmeticUniformSweepSite.parent S)).
 eapply(prepare_return G X Z P w base Q U D V T oh th p q _ (s 1)(app s)(label s)(r 9)a _ _ i j A small allow
 (and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 S))ready(and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 S)))edge parent).
 - eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply eq_reflexivity.
 - exact(ArithmeticDevelopedRigidReturn.not_lambda G TApp(ArithmeticTreeCodes.pair_term(s 2)(s 3))(app s)ltac:(discriminate)(eq_reflexivity _ _)).
 - exact lambda.
 - exact request0.
 - exact go.
Qed.
Theorem at_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A (small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(V0:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (request0:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(go:use_return G(sx z X)(st z Z)(sp z P)(ss z w)p(s 1)(app s)(label s)(r 9)a i j A):derives G A.
Proof. eapply(prepare_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A small allow S E V0 F cp N lambda request0).
 eapply classified;[exact small|exact go]. Qed.

End ArithmeticDevelopedRegisteredBeta.
Print Assumptions ArithmeticDevelopedRegisteredBeta.at_return.
Print Assumptions ArithmeticDevelopedRegisteredBeta.at_site.
