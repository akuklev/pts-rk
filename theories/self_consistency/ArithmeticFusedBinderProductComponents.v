(** Substitution, lifting and both physical child histories for the same
    hidden product. All four component endpoints use the parent's deadline. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticDomainSyntax ArithmeticSourceLocations ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticProjectedNormalSweeps
 ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedNestedHistories ArithmeticParallelPassBounds ArithmeticBinaryConstructors
 ArithmeticGreedyProductProjection ArithmeticDevelopedProjectedHistory ArithmeticDevelopedCompactPackage ArithmeticFusedBinderProjectedHistory
 ArithmeticFusedBinderProductInputs ArithmeticFusedBinderProductPasses.
Module ArithmeticFusedBinderProductComponents.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation res:=ArithmeticProjectedSweepTerms.result. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation shift K u x:=(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;x]).
Local Opaque iterate.
Definition table_bound G e mid len v K (w:paid G e mid len v)(room:derives G(funded v K)):
 derives G(Le(iterate 153(iterate 21(src mid)))(syntax_bound K)).
Proof.
 assert(base:derives G(Le(src mid)(dst v))).
 { eapply transitive;[unfold src,ArithmeticProjectedSweepWindow.start_value;apply(height_monotone 256 432);lia|exact(ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w)]. }
 eapply transitive;[apply monotone,monotone;exact base|unfold dst;rewrite <-!iterate_add;eapply transitive;[apply(height_monotone _ 850);lia|exact(and_left _ _ _ room)]].
Qed.
Definition both G W v p n k u A B len y z K X:=forall J f lifted a b ca cb ha hb,mv G J f->
 derives J(shift(rename_parameters f K)(rn f u)lifted)->derives J(Eq(rn f y)(pi a b))->derives J(Eq(rn f z)(pi ca cb))->
 val J(rn f W)(rn f n)(rn f k)(rn f u)(rn f A)a->val J(rn f W)(Succ(rn f n))(Succ(rn f k))lifted(rn f B)b->
 derives J(res(rn f(dst v))(act f p)(rn f n)a(rn f len)ca ha)->derives J(res(rn f(dst v))(act f p)(Succ(rn f n))b(rn f len)cb hb)->derives J(rename_formula f X).
Theorem open_product G e mid len v p K n k u A B y z H X (w:paid G e mid len v)(tables:derives G(ready(dst v)p))
 (nn:derives G(Le n(src mid)))(mk:derives G(conditions K))(room:derives G(funded v K))
 (whole:val G(iterate 21(src mid))n k u(pi A B)y)(tr:derives G(res(dst v)p n y len z H))
 (go:both G(iterate 21(src mid))v p n k u A B len y z K X):derives G X.
Proof.
 pose(price:=ArithmeticFusedBinderProjectedHistory.initial_size _ _ _ _ _ _ _ nn whole).
 pose(scope:=ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ whole). pose(mr:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ whole).
 pose(cost:=table_bound _ _ _ _ _ _ w room).
 eapply(ArithmeticFusedBinderProductInputs.split_input G _ n k u A B y X whole).
 intros J f lifted a b m raw_shape sh left right.
 pose(win:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m w).
 pose proof(m _ tables)as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb.
 pose proof(m _ tr)as pass;rewrite ArithmeticProjectedSweepTerms.result_ren in pass.
 pose proof(m _ price)as fee;cbn[rename_formula rename_term]in fee;unfold ArithmeticProjectedSweepWindow.start_value in fee;rewrite iterate_rename in fee.
 pose proof(m _ mr)as model0;rewrite model_rename,iterate_rename in model0.
 pose proof(m _ cost)as cost0;cbn[rename_formula]in cost0;rewrite iterate_rename in cost0.
 pose proof(m _ mk)as mk0;rewrite conditions_rename in mk0.
 pose(fixed:=ArithmeticModelCarrier.original_fact J _ _ _ _ Shift _ cost0 model0(original_model _ _ mk0)sh).
 unfold dst in tb,pass;rewrite iterate_rename in tb,pass.
 pose(proj0:=ArithmeticFusedBinderProductPasses.project J _ (moved f mid)(rn f len)(rn f v)(act f p)(rn f n)(rn f y)a b(rn f z)(rn f H)win tb
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope)fee raw_shape pass).
 eapply(ArithmeticGreedyProductProjection.open_projected _ _ _ _ _ _ _ _ _ proj0).
 intros L g ca cb ha hb more ends;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun j=>g(f j)).
 pose proof(more _ (and_right _ _ _ pass))as size;cbn[rename_formula rename_term]in size;rewrite iterate_rename in size.
 rewrite ArithmeticParallelPassBounds.runs_rename in ends;unfold dst in ends;rewrite iterate_rename in ends.
 pose(passes:=ArithmeticFusedBinderProductPasses.unpack L(rn g(rn f v))(act g(act f p))(rn g(rn f n))(rn g a)(rn g b)(rn g(rn f z))(rn g(rn f len))ca cb ha hb size ends).
 pose(lv:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ _ _ more left).
 pose(rv:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ _ _ more right).
 pose proof(more _ fixed)as shift0;rewrite fact_rename in shift0;cbn[map]in shift0.
 pose proof(more _ raw_shape)as start;cbn[rename_formula]in start;rewrite ArithmeticBinaryConstructors.binary_rename in start.
 eapply(go L fg (rn g lifted)(rn g a)(rn g b)ca cb ha hb(join _ _ _ _ _ m more)).
 - change(derives L(fact(rn g(rn f(syntax_table K)))(Succ(rn g(rn f(syntax_bound K))))Shift[Zero;rn g(rn f u);rn g lifted]))in shift0;repeat rewrite rename_term_comp in shift0;exact shift0.
 - repeat rewrite rename_term_comp in start;exact start.
 - pose(end0:=and_left _ _ _ ends);repeat rewrite rename_term_comp in end0;exact end0.
 - repeat rewrite rename_term_comp in lv;exact lv.
 - cbn[rename_term]in rv;repeat rewrite rename_term_comp in rv;exact rv.
 - pose(l:=and_left _ _ _ passes);unfold res,dst,act in l|-*;rewrite iterate_rename;repeat rewrite rename_term_comp in l;exact l.
 - pose(r:=and_right _ _ _ passes);unfold res,dst,act in r|-*;rewrite iterate_rename;repeat rewrite rename_term_comp in r;exact r.
Qed.
End ArithmeticFusedBinderProductComponents.
Print Assumptions ArithmeticFusedBinderProductComponents.open_product.
