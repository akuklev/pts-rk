(** A physical source outside the application constructor answers every
    registered query through its original nonapplication source. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticFusedOccurrenceCopyHead
 ArithmeticDevelopedPhysicalSourceQueries ArithmeticDevelopedPhysicalApplicationOrigin ArithmeticDevelopedRegisteredPriceInduction ArithmeticDevelopedEndpointLeaf
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedSourcePolicy ArithmeticDevelopedFiringDecrease ArithmeticDevelopedDeclarationLink
 ArithmeticDevelopedSelectedBetaQueries ArithmeticSelectedStampLeaves ArithmeticOffsetSubstitutionSetup ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedOffsetInduction ArithmeticFusedOccurrenceCopyTree ArithmeticUniformStampObservers ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticTypingRowDescent ArithmeticFusedSymbolicOffsetRoot
 ArithmeticTypingOffsetParameters ArithmeticTypedSourceTransfer ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalQueryLeaves.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rm:=rename_parameters.
Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation both:=ArithmeticDevelopedSelectedBetaQueries.both. Local Abbreviation resp:=ArithmeticDevelopedPhysicalSourceQueries.response.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation clock:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Theorem at_leaf G X Z P w I U0 D V C oh th (a:nat->term) p n t U l u m g h F L q y b K H T R budget v r k D0 arg Y
 (Q:=obs X)(M:=dst H T R)(auth:derives G(grant X Z P w I U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (entry:derives G(reg X Z P w a t l u m U g h))(first:bd G p(a 4)u m)(last:bd G p n F L)(past:derives G(path p(key(a 4)u m)(key n F L)))
 (leaf:derives G(Not(shape false t)))(tables:derives G(grid q))(step:derives G(seen q n F L y b))
 (syntax:derives G(ArithmeticCheckerFacts.model(q 3)(q 2)(Succ(q 3))))(machine:derives G(ArithmeticUniformStampObservers.models p))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))(link:derives G(ArithmeticDevelopedDeclarationLink.declared Q(w 3)(w 4)(w 1)V))
 (res:sup G Q K M H T R budget v r)(paid:derives G(clock Q K M H v r(ord Q)))(place:derives G(scene Q H v r n k(a 1)D0 arg))(my:derives G(ArithmeticTypedSourceTransfer.models Y)):
 derives G(both Q K Y(a 0)(a 1)D0 p n k arg U F L y b).
Proof.
 apply and_intro.
 - exact(ArithmeticDevelopedRegisteredPriceInduction.at_sweep G X Z P w I U0 D V C oh th a p n t U l u m g h F L q y b auth level entry first last past leaf tables step syntax machine).
 - exact(ArithmeticDevelopedEndpointLeaf.at_sweep G X Z P w I U0 D V C oh th a p n t U l u m g h F L q y b K H T R budget v r k D0 arg Y auth level entry first last past leaf
   tables step syntax machine ready root link res paid place my).
Qed.
Theorem at_source G X Z P w I U0 D V C oh th (a:nat->term) p n F L q y b K H T R budget v r k D0 arg Y
 (Q:=obs X)(M:=dst H T R)(auth:derives G(grant X Z P w I U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (leaf:derives G(Not(shape false F)))(tables:derives G(grid q))(step:derives G(seen q n F L y b))
 (syntax:derives G(ArithmeticCheckerFacts.model(q 3)(q 2)(Succ(q 3))))(machine:derives G(ArithmeticUniformStampObservers.models p))
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(root:derives G(Eq(w 0)(Succ(w 3))))(link:derives G(ArithmeticDevelopedDeclarationLink.declared Q(w 3)(w 4)(w 1)V))
 (res:sup G Q K M H T R budget v r)(paid:derives G(clock Q K M H v r(ord Q)))(place:derives G(scene Q H v r n k(a 1)D0 arg))(my:derives G(ArithmeticTypedSourceTransfer.models Y)):
 derives G(resp X Z P w K Y a D0 p n k arg F L y b).
Proof.
 apply ArithmeticDevelopedPhysicalSourceQueries.introduce;intros J f t l u m U g h move node first last trace.
 pose proof(move _ auth)as grant0;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in grant0.
 pose proof(move _ leaf)as head;unfold Not in head;cbn[rename_formula]in head;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in head.
 pose proof(move _ machine)as bank;rewrite ArithmeticUniformStampObservers.models_ren in bank.
 pose(source:=ArithmeticDevelopedPhysicalApplicationOrigin.original_leaf J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f I)(rn f U0)(rn f D)(rn f V)(rn f C)(rn f oh)(rn f th)
  (rr f a)t U l u m g h(rr f p)(rn f n)(rn f F)(rn f L)grant0 node bank(pair(pair first last)trace)head).
 eapply(at_leaf J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f I)(rn f U0)(rn f D)(rn f V)(rn f C)(rn f oh)(rn f th)(rr f a)(rr f p)(rn f n)t U l u m g h
 (rn f F)(rn f L)(rr f q)(rn f y)(rn f b)(rm f K)(rf f H)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f k)(rn f D0)(rn f arg)(rm f Y)
 grant0(move _ level)node first last trace source).
 - unfold grid in tables;lift move tables ArithmeticLiftedPassProgram.model_ren.
 - unfold seen in step;lift move step ArithmeticLiftedPassProgram.fact_ren.
 - lift move syntax ArithmeticCheckerFacts.model_rename.
 - exact bank.
 - lift move ready ArithmeticSelectedStampLeaves.ready_ren.
 - exact(move _ root).
 - lift move link ArithmeticDevelopedDeclarationLink.declared_ren.
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move res).
 - lift move paid ArithmeticFusedOperandStamp.row_ren.
 - lift move place ArithmeticFusedOperandScene.scene_ren.
 - lift move my ArithmeticTypedSourceTransfer.models_rename.
Qed.
End ArithmeticDevelopedPhysicalQueryLeaves.
Print Assumptions ArithmeticDevelopedPhysicalQueryLeaves.at_source.
