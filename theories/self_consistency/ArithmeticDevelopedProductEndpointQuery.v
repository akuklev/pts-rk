(** A source grade query also answers at every read of a classifier known
    to be a product. The actual read supplies the two numeric grades through
    the original typing clock, including under a dependent binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticBinaryConstructors
 ArithmeticSelectedStampWitness ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticHereditaryNormalSyntax
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticTypingRowDescent ArithmeticSourceModelWitnesses
 ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedRegisteredLeafClock ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticDevelopedDeclaredComponentGrades ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopySweepCode ArithmeticUniformRankedNodes ArithmeticRankedLookupInterfaces
 ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticFusedPathDeclarationApplicationSource ArithmeticArgumentPruning.
Module ArithmeticDevelopedProductEndpointQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Abbreviation sweep:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation ep:=ArithmeticDevelopedEndpointPriceQuery.query.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation gr:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation keep:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation occurs:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Lemma change_key G Q N E p n U F L key next (same:derives G(Eq key next))(old:derives G(sweep Q N E p n U F L key)):
 derives G(sweep Q N E p n U F L next).
Proof.
 pose(cast:=eq_subst G key next(sweep(rm S Q)(shift_term N)(shift_term E)(rr S p)(shift_term n)(shift_term U)(shift_term F)(shift_term L)(Var 0))same).
 unfold inst in cast;rewrite !ArithmeticDevelopedSweepPriceQuery.query_sub,!parameters_inst,!instantiate_shift_term in cast.
 match type of cast with derives _ (sweep _ _ _ ?p0 _ _ _ _ _) -> derives _ (sweep _ _ _ ?p1 _ _ _ _ _) =>
 rewrite (ArithmeticDevelopedSweepPriceQuery.query_ext _ _ _ p0 p _ _ _ _ _ (fun i=>instantiate_shift_term _ _)),
 (ArithmeticDevelopedSweepPriceQuery.query_ext _ _ _ p1 p _ _ _ _ _ (fun i=>instantiate_shift_term _ _))in cast end.
 exact(cast old).
Qed.
Lemma answer G X K F T R budget v r n k E D u U cb raw script A B Y a i b j p t l y mark ann body
 (Q:=obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D u))(subject:derives G(ty Q(Succ n)E U(srt cb)))(normal:derives G(norm M(Succ n)U))
 (product:derives G(prod U))(actual:derives G(row K n k u U raw script(pi A B)))(my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (grades:derives G(gr Y n D A B a i b j))(source:derives G(sweep Q(Succ n)E p n U t l(pair y mark)))
 (literal:derives G(Eq y(lam ann body)))(guard:derives G(keep p n t l y mark)):
 derives G(rd(pars p)n y mark i j).
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(original:=and_intro _ _ _ subject(ArithmeticTypingRowDescent.from_typing G Q(Succ n)E U(srt cb)mq subject)).
 eapply(ArithmeticDevelopedRegisteredLeafClock.at_product G X K F T R budget v r(ord Q)n k E D u U cb raw script A B Y a i b j _
  res paid(ArithmeticOrderDeductions.reflexive G _)place original normal product actual my grades).
 intros J f A0 B0 ca db more shape prices;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose proof(more _ source)as query;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in query.
 pose proof(more _ literal)as head;cbn[rename_formula]in head;rewrite ArithmeticBinaryConstructors.binary_rename in head.
 exact(ArithmeticDevelopedSweepPriceQuery.use J(obs(rx f X))(Succ(rn f n))(rn f E)(rr f p)(rn f n)(rn f U)(rn f t)(rn f l)(rn f y)(rn f mark)
 A0 B0 ca(rn f i)db(rn f j)(rn f ann)(rn f body)query head shape prices ltac:(lift more guard ArithmeticFusedOccurrenceCopySweepCode.keeps_ren)).
Qed.
Theorem from_source G X K F T R budget v r n k E D u U Y p t l y mark term0
 (Q:=obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D u))(typed:derives G(ty Q(Succ n)E term0 U))(product:derives G(prod U))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(source:derives G(sweep Q(Succ n)E p n U t l(pair y mark))):
 derives G(ep Q K Y E D p n k u U t l(pair y mark)).
Proof.
 pose(normal:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res typed).
 apply ArithmeticDevelopedEndpointPriceQuery.introduce_at_output;intros J f cb raw script A B a i b j y0 m0 ann body more ty0 actual grades ey eb literal guard.
 pose proof(more _ source)as query;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in query.
 pose(next:=change_key J(obs(rx f X))(Succ(rn f n))(rn f E)(rr f p)(rn f n)(rn f U)(rn f t)(rn f l)_ _
  (ArithmeticCallCongruence.pair_equal _ _ _ _ _ ey eb)query).
 exact(answer J(rx f X)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f U)
  cb raw script A B(rm f Y)a i b j(rr f p)(rn f t)(rn f l)y0 m0 ann body
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)ltac:(lift more paid ArithmeticFusedOperandStamp.row_ren)
  ltac:(lift more place ArithmeticFusedOperandScene.scene_ren)ty0 ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename)
  ltac:(lift more product ArithmeticFusedPathDeclarationRecoveredProduct.product_ren)actual ltac:(lift more my ArithmeticTypedSourceTransfer.models_rename)grades next literal guard).
Qed.
End ArithmeticDevelopedProductEndpointQuery.
Print Assumptions ArithmeticDevelopedProductEndpointQuery.from_source.
