(** At the actual operand sweep, the counted product read from the caller
    reaches the two components of the physical callee's returned classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare
 ArithmeticCapturedLowerEntry ArithmeticCapturedBinderRead ArithmeticCapturedLiteralEntry ArithmeticFusedHigherCalleeHistory ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticDevelopedCallerSweep ArithmeticDevelopedRootProductSquare ArithmeticFusedSelectedResultProduct ArithmeticDevelopedSelectedContractum
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticDomainSyntax
 ArithmeticSelectedStampWitness ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedRootOperand ArithmeticDevelopedRestoredRead ArithmeticDevelopedCallerFormation
 ArithmeticTypedEnvironmentSyntax ArithmeticOriginalApplicationOccurrences ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedQuerySource.
Module ArithmeticDevelopedRootProductHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove. Local Abbreviation tabs:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation pi:=(binary TPi). Local Abbreviation readings:=ArithmeticFusedHigherCalleeHistory.observed_components.
Local Abbreviation output:=ArithmeticFusedSelectedResultProduct.prepared_output. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation form0:=ArithmeticDevelopedCallerFormation.data. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.

Definition observation G (s:nat->term) k u L H arg price e Z:=forall J f v l b old new,mv G J f->
 wit J Shift[Zero;rn f u;v]->wit J Substitute[rn f k;rn f u;rn f L;l]->wit J Substitute[Succ(rn f k);v;rn f H;b]->
 wit J Substitute[Zero;rn f arg;rn f(s 4);old]->advance J(rn f(s 0))(rn f(s 4))(rn f(s 2))old new->
 forall site:exposed J(rn f(s 0))old new l b(rn f price),
 forall K g Y count da db a c sa i sb j,mv J K g->derives K(conditions Y)->
 derives K(Le(Add(rn g(ArithmeticFusedSymbolicResidualProduct.actual_count _ _ _ _ _ _ _ site))count)(rn g(rn f e)))->
 derives K(Eq count(ArithmeticCapturedBinderRead.script false da db))->derives K(Eq(rn g(rn f(s 6)))(pi a c))->
 derives K(readings Y(rn g(rn f(s 0)))(rn g(rn f(s 1)))(rn g(rn f(s 10)))
 (rn g(ArithmeticFusedSymbolicResidualProduct.left_after _ _ _ _ _ _ _ site))
 (rn g(ArithmeticFusedSymbolicResidualProduct.right_after _ _ _ _ _ _ _ site))a c da db sa i sb j)->
 derives K(rename_formula g(rename_formula f Z)).
Definition traced G n swept cod k u L H arg price Z:=forall J f v l b old new,mv G J f->
 wit J Shift[Zero;rn f u;v]->wit J Substitute[rn f k;rn f u;rn f L;l]->wit J Substitute[Succ(rn f k);v;rn f H;b]->
 wit J Substitute[Zero;rn f arg;rn f cod;old]->advance J(rn f n)(rn f cod)(rn f swept)old new->
 exposed J(rn f n)old new l b(rn f price)->derives J(rename_formula f Z).
Lemma trace G q n swept cod k u L H arg mark label price Z
 (tables:derives G(tabs q))(raw0:derives G(model(q 3)(q 2)(Succ(q 3))))(sweep:derives G(seen q n arg mark swept label))
 (go:traced G n swept cod k u L H arg price Z):output G n k u L H arg cod price Z.
Proof.
 intros J f v l b old W A C D R N T S j more sh left right sub chain fee path scopes _.
 pose proof(more _ tables)as tq;unfold tabs in tq;rewrite ArithmeticLiftedPassProgram.model_ren in tq.
 eapply(ArithmeticDevelopedCallerSweep.at_copied_argument J(rr f q)(rn f n)(rn f arg)(rn f mark)(rn f swept)(rn f label)(rn f cod)
 old l b(rn f price)W A C D R N T S j(rename_formula f Z)tq ltac:(lift more raw0 model_rename)
 ltac:(lift more sweep ArithmeticLiftedPassFunctionality.seen_ren)scopes sub chain fee path).
 intros K g new ext edge site.
 pose(fg:=fun z=>g(f z));pose(m:=join _ _ _ _ _ more ext).
 repeat rewrite rename_term_comp in edge;repeat rewrite rename_term_comp in site.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(raw1:=wm _ _ _ _ _ ext sub);cbn[map rename_term]in raw1;repeat rewrite rename_term_comp in raw1.
 pose(sh1:=wm _ _ _ _ _ ext sh);cbn[map rename_term]in sh1;repeat rewrite rename_term_comp in sh1.
 pose(l1:=wm _ _ _ _ _ ext left);cbn[map rename_term]in l1;repeat rewrite rename_term_comp in l1.
 pose(b1:=wm _ _ _ _ _ ext right);cbn[map rename_term]in b1;repeat rewrite rename_term_comp in b1.
 exact(go K fg(rn g v)(rn g l)(rn g b)(rn g old) new m sh1 l1 b1 raw1 edge site).
Qed.
Theorem at_sweep G M q s t x h y e k u L H arg mark label price Z (mc:derives G(conditions M))(receipt:derives G(lower M s t x h y e))
 (tables:derives G(tabs q))(raw0:derives G(model(q 3)(q 2)(Succ(q 3))))(sweep:derives G(seen q(s 0)arg mark(s 2)label))
 (go:observation G s k u L H arg price e Z):output G(s 0)k u L H arg(s 4)price Z.
Proof.
 eapply(trace G q(s 0)(s 2)(s 4)k u L H arg mark label price Z tables raw0 sweep).
 intros J f v l b old new more sh left right sub edge site.
 pose proof(more _ receipt)as lr;rewrite ArithmeticCapturedLowerEntry.row_ren in lr.
 eapply(ArithmeticFusedHigherCalleeHistory.at_row J(rename_parameters f M)(rr f s)(rn f t)(rn f x)(rn f h)(rn f y)(rn f e)
 old new l b(rn f price)(rename_formula f Z)ltac:(lift more mc conditions_rename)lr edge site).
 exact(go J f v l b old new more sh left right sub edge site).
Qed.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation result0:=ArithmeticDevelopedCallerFormation.result. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Definition requested G X w N E a T(o s:nat->term)arg B Z:=forall J f L H,mv G J f->
 derives J(form0(rename_parameters f(obs X))(rn f N)(rn f E)(rn f a)(rn f(o 1))(rn f(o 6))(rn f(o 7))(rn f T)(rn f(o 5))L H)->
 traced J(rn f(w 3))(rn f(s 0))(rn f B)(rn f(w 4))(rn f(w 5))L H(rn f arg)(rn f(o 7))(rename_formula f Z).
Theorem at_firing G X w N E fn a T o D V B arg mark q F stamp out label i s Z
 (cfg:derives G(conditions(obs X)))(cut:derives G(Le(w 4)(w 3)))(level:derives G(Eq N(Succ(w 3))))(replace:derives G(ty(obs X)(w 3)D(w 5)V))
 (old:derives G(orig X N E fn a T o))(demand:derives G(result0(obs X)N E a(o 1)(o 6)(o 7)T(o 5)))
 (machine:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))(operand:derives G(ArithmeticDevelopedRootOperand.input X w E a(o 0)(o 12)arg mark))
 (restore:ArithmeticDevelopedRestoredRead.recovery G(w 3)(w 5)(w 4)V(o 0)(o 1))(classifier:derives G(Eq V(pi(s 2)B)))
 (tables:derives G(tabs q))(raw0:derives G(model(q 3)(q 2)(Succ(q 3))))(firing:derives G(run(fields q arg mark i)F stamp(w 3)out label s))
 (go:requested G X w N E a T o s arg B Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedRootProductSquare.at_firing G X w N E fn a T o D V(s 2)B arg mark Z cfg cut level replace old demand machine operand restore classifier).
 intros J f L H more data.
 assert(sweep:derives G(seen q(w 3)arg mark(s 0)(s 1)))by exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ firing))).
 pose proof(more _ tables)as tq;unfold tabs in tq;rewrite ArithmeticLiftedPassProgram.model_ren in tq.
 exact(trace J(rr f q)(rn f(w 3))(rn f(s 0))(rn f B)(rn f(w 4))(rn f(w 5))L H(rn f arg)(rn f mark)(rn f(s 1))(rn f(o 7))(rename_formula f Z)
 tq ltac:(lift more raw0 model_rename)ltac:(lift more sweep ArithmeticLiftedPassFunctionality.seen_ren)(go J f L H more data)).
Qed.
End ArithmeticDevelopedRootProductHistory.
Print Assumptions ArithmeticDevelopedRootProductHistory.at_sweep.
Print Assumptions ArithmeticDevelopedRootProductHistory.at_firing.
