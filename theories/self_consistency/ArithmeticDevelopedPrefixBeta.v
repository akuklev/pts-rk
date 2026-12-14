(** Buy the classifier at the copied application, follow the whole
    registered argument prefix and consume the actual sweep at beta. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDevelopedInsertionModels ArithmeticDevelopedInsertedArgument ArithmeticDevelopedCallerPrefix
 ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedClassifierTravel ArithmeticFusedSelectedResultSource ArithmeticFusedSelectedResultProduct ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicResidualProduct ArithmeticDevelopedSelectedContractum ArithmeticLiftedPassConstructors
 ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformStampObservers ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticDevelopedPrefixBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation packet:=ArithmeticDevelopedInsertionModels.packet.
Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Definition lift_bounds G p n arg tag J f (ext:mv G J f)(b:bounds G p n arg tag):bounds J(rr f p)(rn f n)(rn f arg)(rn f tag).
Proof. destruct b as [[u v] w];split;[split|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(ext _ u)|exact(ext _ v)|exact(ext _ w)]. Defined.
Definition result G m x v price j target:=forall J f c total l b next,mv G J f->
 packet J(rn f m)(rn f x)c total l b(rn f j)->advance J(rn f m)c(rn f v)total next->
 exposed J(rn f m)total next l b(rn f price)->derives J(rename_formula f target).
Local Abbreviation vertex:=ArithmeticDevelopedClassifierOffsets.vertex.
Definition tracked_result G root m x v price j target:=forall J f c total l b next,mv G J f->
 packet J(rn f m)(rn f x)c total l b(rn f j)->advance J(rn f m)c(rn f v)total next->
 exposed J(rn f m)total next l b(rn f price)->
 ArithmeticDevelopedClassifierTravel.certificate J(rn f root)(vertex(rn f m)(rn f x)c total l b)->derives J(rename_formula f target).
Theorem tracked_sweep G p q n arg tag m x a v out cod total l b j price target
 (old:packet G n arg cod total l b j)(bound:derives G(Le j price))(src:bounds G p n arg tag)(dst:bounds G p m x a)
 (history:derives G(path p(key n arg tag)(key m x a)))(pt:derives G(tables q))(mt:derives G(model(q 3)(q 2)(Succ(q 3))))
 (actual:derives G(seen q m x a v out))(go:tracked_result G(vertex n arg cod total l b) m x v price j target):derives G target.
Proof.
 eapply(ArithmeticDevelopedCallerPrefix.tracked G p n arg tag m x a cod total l b j target old src dst history).
 intros J f c s y z ext pay hist;pose proof(ext _ pt)as pass;unfold tables in pass;rewrite ArithmeticLiftedPassProgram.model_ren in pass.
 eapply(ArithmeticDevelopedInsertedArgument.at_sweep J(rr f q)(rn f m)(rn f x)c s y z(rn f j)(rn f price)(rn f a)(rn f v)(rn f out)_ pay
 (ext _ bound)pass ltac:(lift ext mt model_rename)ltac:(lift ext actual ArithmeticLiftedPassFunctionality.seen_ren)).
 intros K g next more edge site;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in edge;repeat rewrite rename_term_comp in site.
 pose(receipt:=ArithmeticDevelopedInsertedArgument.moved _ _ _ _ _ _ _ _ _ _ more pay);clearbody receipt;repeat rewrite rename_term_comp in receipt.
 pose(h0:=ArithmeticDevelopedClassifierTravel.moved _ _ _ _ _ more hist);clearbody h0;repeat rewrite ArithmeticDevelopedClassifierOffsets.vertex_ren in h0;repeat rewrite rename_term_comp in h0.
 eapply(go K _ _ _ _ _ next(join _ _ _ _ _ ext more)receipt edge site);rewrite ArithmeticDevelopedClassifierOffsets.vertex_ren;exact h0.
Qed.
Theorem sweep G p q n arg tag m x a v out cod total l b j price target
 (old:packet G n arg cod total l b j)(bound:derives G(Le j price))(src:bounds G p n arg tag)(dst:bounds G p m x a)
 (history:derives G(path p(key n arg tag)(key m x a)))(pt:derives G(tables q))(mt:derives G(model(q 3)(q 2)(Succ(q 3))))
 (actual:derives G(seen q m x a v out))(go:result G m x v price j target):derives G target.
Proof.
 eapply(tracked_sweep G p q n arg tag m x a v out cod total l b j price target old bound src dst history pt mt actual).
 intros J f c s y z next move packet0 edge exposed0 _;exact(go J f c s y z next move packet0 edge exposed0).
Qed.
Definition purchased G n k u B L H arg m x v price target:=forall J f ur br raised l b s j,mv G J f->
 wit J Shift[Zero;rn f u;ur]->wit J Substitute[Succ(rn f k);ur;rn f B;br]->
 wit J Shift[Zero;rn f u;raised]->wit J Substitute[rn f k;rn f u;rn f L;l]->wit J Substitute[Succ(rn f k);raised;rn f H;b]->
 packet J(rn f n)(rn f arg)br s l b j->derives J(Le j(rn f price))->
 result J(rn f m)(rn f x)(rn f v)(rn f price)j(rename_formula f target).
Definition tracked_purchase G n k u B L H arg m x v price target:=forall J f ur br raised l b s j,mv G J f->
 wit J Shift[Zero;rn f u;ur]->wit J Substitute[Succ(rn f k);ur;rn f B;br]->
 wit J Shift[Zero;rn f u;raised]->wit J Substitute[rn f k;rn f u;rn f L;l]->wit J Substitute[Succ(rn f k);raised;rn f H;b]->
 packet J(rn f n)(rn f arg)br s l b j->derives J(Le j(rn f price))->
 tracked_result J(vertex(rn f n)(rn f arg)br s l b)(rn f m)(rn f x)(rn f v)(rn f price)j(rename_formula f target).
Theorem tracked_beta G p q n k u B L H arg tag m x a F l y ob i s price target
 (src:bounds G p n arg tag)(dst:bounds G p m x a)(route:derives G(path p(key n arg tag)(key m x a)))
 (pt:derives G(tables q))(mt:derives G(model(q 3)(q 2)(Succ(q 3))))(fire:derives G(run(fields q x a i)F l m y ob s))
 (go:tracked_purchase G n k u B L H arg m x(s 0)price target):ArithmeticFusedSelectedResultSource.prepared_offer G n k u B L H arg price target.
Proof.
 intros K g ur br mv0 su sb J f raised dom body total W A P S R N Z T j mv1 sh ds cs sub ch fee walk supply endpoint.
 pose(gf:=fun i=>f(g i));pose(ext:=join _ _ _ _ _ mv0 mv1);rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in sh;repeat rewrite rename_term_comp in ds;repeat rewrite rename_term_comp in cs;repeat rewrite rename_term_comp in fee;
 repeat rewrite rename_term_comp in sub;repeat rewrite rename_term_comp in supply;repeat rewrite rename_term_comp in endpoint;repeat rewrite rename_term_comp in walk.
 eapply(ArithmeticDevelopedInsertedArgument.seed J(rn gf n)(rn gf arg)(rn f br)total dom body j W A P S R N Z T _ supply endpoint sub ch walk).
 intros E z more original;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fgz:=fun i=>z(gf i));pose(all0:=join _ _ _ _ _ ext more).
 repeat rewrite rename_term_comp in original.
 pose proof(all0 _ pt)as pass;unfold tables in pass;rewrite ArithmeticLiftedPassProgram.model_ren in pass.
 pose proof(all0 _ route)as history;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in history.
 assert(r:derives G(seen q m x a(s 0)(s 1)))by(exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fire)))).
 pose proof(more _ fee)as bound;cbn[rename_formula]in bound;repeat rewrite rename_term_comp in bound.
 eapply(tracked_sweep E(rr fgz p)(rr fgz q)(rn fgz n)(rn fgz arg)(rn fgz tag)(rn fgz m)(rn fgz x)(rn fgz a)(rn fgz(s 0))(rn fgz(s 1))_
 (rn z total)(rn z dom)(rn z body)(rn z j)(rn fgz price)_ original bound(lift_bounds _ _ _ _ _ _ _ all0 src)(lift_bounds _ _ _ _ _ _ _ all0 dst)
 history pass ltac:(lift all0 mt model_rename)ltac:(lift all0 r ArithmeticLiftedPassFunctionality.seen_ren)).
 pose(later:=join _ _ _ _ _ mv1 more).
 pose(su0:=ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ later su);pose(sb0:=ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ later sb).
 pose(sh0:=ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ more sh);pose(ds0:=ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ more ds);pose(cs0:=ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ more cs).
 cbn[map rename_term]in su0,sb0,sh0,ds0,cs0;repeat rewrite rename_term_comp in su0;repeat rewrite rename_term_comp in sb0;repeat rewrite rename_term_comp in sh0;repeat rewrite rename_term_comp in ds0;repeat rewrite rename_term_comp in cs0.
 exact(go E fgz _ _ _ _ _ _ _ all0 su0 sb0 sh0 ds0 cs0 original bound).
Qed.
Theorem at_beta G p q n k u B L H arg tag m x a F l y ob i s price target
 (src:bounds G p n arg tag)(dst:bounds G p m x a)(route:derives G(path p(key n arg tag)(key m x a)))
 (pt:derives G(tables q))(mt:derives G(model(q 3)(q 2)(Succ(q 3))))(fire:derives G(run(fields q x a i)F l m y ob s))
 (go:purchased G n k u B L H arg m x(s 0)price target):ArithmeticFusedSelectedResultSource.prepared_offer G n k u B L H arg price target.
Proof.
 eapply(tracked_beta G p q n k u B L H arg tag m x a F l y ob i s price target src dst route pt mt fire).
 intros J f ur br raised dom body total j move su sb sh ds cs original fee K g c r b1 b2 next more packet0 edge exposed0 _.
 exact(go J f ur br raised dom body total j move su sb sh ds cs original fee K g c r b1 b2 next more packet0 edge exposed0).
Qed.
End ArithmeticDevelopedPrefixBeta.
Print Assumptions ArithmeticDevelopedPrefixBeta.at_beta.
Print Assumptions ArithmeticDevelopedPrefixBeta.tracked_beta.
