(** An original hidden term at a retained binder has a substituted value
    and a sweep history in the pass tables of the actual source endpoint.
    Both the substitution table and its output fit before the first sweep. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedHiddenSweepWindow
 ArithmeticProjectedRawInput ArithmeticProjectedInputPrice ArithmeticTypedModelSyntax ArithmeticFusedZeroBinderPrice ArithmeticNeutralSquareHeights ArithmeticSourceLocations
 ArithmeticSourceWindowBudget ArithmeticSourceBinderLayout ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceLocalSweeps ArithmeticTowerFixedIteration
 ArithmeticSourceStageConstruction ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticParallelRoundResources ArithmeticModelCarrier ArithmeticSourceModelWitnesses
 ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters ArithmeticFixedOriginOperations ArithmeticFusedSymbolicFreshLookup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticPolynomialWorkerScope ArithmeticNormalizedProgram
 ArithmeticParallelPassObservation ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticSelectedDeclarationTransport.
Module ArithmeticFusedHiddenRawHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation hist:=ArithmeticFusedHiddenSweepWindow.history.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation raw M k u t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]).
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation age:=ArithmeticFusedSymbolicVariableDepth.depth.
Lemma start G e mid stop grade v q (window:win G e mid stop grade v q):derives G(Le(iterate 384(digit mid))v).
Proof.
 pose(pay:=and_right _ _ _ (ArithmeticFusedHiddenSweepWindow.window window)).
 eapply(ArithmeticSourceWindowBudget.repeated 0 G(e 3)(e 4)(e 5)(e 6)(ArithmeticTowerFixedIteration.advance 384(index mid))
 (ArithmeticTypedSourceLocalSweeps.final mid grade)(iterate 384(digit mid)) v (ArithmeticFusedHiddenSweepWindow.tower window)).
 - apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,ArithmeticSourceBinderLayout.ordered|exact(and_left _ _ _ pay)].
 - exact(and_right _ _ _ pay). - exact(ArithmeticFusedHiddenSweepWindow.terminal window).
Qed.
Local Opaque iterate.
Definition produced G M q v n k u t i X:=forall J f x,mv G J f->derives J(raw(rename_parameters f M)(rn f k)(rn f u)(rn f t)x)->
 sc J(rn f n)x->derives J(Le x(rn f v))->derives J(hist(rn f v)(rr f q)(rn f n)x(rn f i))->derives J(rename_formula f X).
Lemma raw_sweeps G e mid stop grade v q M n k u t i X (w:=digit mid)(window:win G e mid stop grade v q)(mm:derives G(conditions M))
 (room:derives G(Le v(syntax_bound M)))(su:sc G n u)(st:sc G(Succ n)t)(cut:derives G(Le k n))
 (nn:derives G(Le n(iterate 79 w)))(uu:derives G(Le u(iterate 79 w)))(tt0:derives G(Le t(iterate 79 w)))
 (rounds:derives G(Le i(Succ grade)))(go:produced G M q v n k u t i X):derives G X.
Proof.
 pose(fund:=start _ _ _ _ _ _ _ window).
 eapply(ArithmeticProjectedRawInput.observe G(iterate 79 w)n k u t X su st cut nn uu tt0);intros J f x move cert.
 rewrite iterate_rename in cert. pose(w1:=rn f w). pose(tab:=ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ cert).
 pose(sx:=ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ cert).
 pose proof(ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ cert)as bx;rewrite <-iterate_add in bx.
 pose proof(move _ fund)as cap;cbn[rename_formula]in cap;rewrite iterate_rename in cap.
 pose(limit:=transitive _ _ _ _ (height_monotone 232 384 ltac:(lia)J w1)cap).
 eapply(go J f x move);[|exact sx|exact(transitive _ _ _ _ bx limit)|].
 - eapply ArithmeticModelCarrier.original_fact;[|exact(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ cert)|lift move(original_model _ _ mm)model_rename|
    exact(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ cert)].
   change(derives J(Le(iterate 153(iterate 79 w1))(rn f(syntax_bound M))));rewrite <-iterate_add;exact(transitive _ _ _ _ limit(move _ room)).
 - eapply(ArithmeticFusedHiddenSweepWindow.run J(rr f e)(moved f mid)(moved f stop)(rn f grade)(rn f v)(rr f q)(rn f n)x(rn f i)
 (ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ move window)sx(move _ rounds)).
   pose proof(move _ nn)as nb;cbn[rename_formula]in nb;rewrite iterate_rename in nb.
   eapply transitive;[exact(sum_bound J(rn f n)x(iterate 232 w1)(transitive _ _ _ _ nb(height_monotone 79 232 ltac:(lia)J w1))bx)|].
   rewrite <-iterate_add;apply height_monotone;lia.
Qed.

Lemma offset G e mid stop grade v q K F T R budget r n k C D u V t B (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(dep:derives G(age(r 0)k n))(pt:derives G(point Q F r n k C D u V))
 (seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))
:derives G(Le u(iterate 79(digit mid))).
Proof.
 pose(ready:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(all0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(mf:=and_left _ _ _ all0). pose(credit:=ArithmeticFusedPathDeclarationProductRanks.credit rs).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep).
 pose(germ:=and_right _ _ _ (and_right _ _ _ (ArithmeticFusedHiddenSweepWindow.stage window))).
 pose(bd:=ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.normal_limit_subst ArithmeticNeutralSquareHeights.original_normal G(seed mid)(digit mid)germ).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)bd)).
 pose(s0:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 seed0)bd).
 pose(s2:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 seed0)bd).
 pose(kb:=transitive _ _ _ _ cut nn). pose(first:=start _ _ _ _ _ _ _ window).
 pose(to_v:=fun a (le:a<=384)=>transitive G _ _ _ (height_monotone a 384 le G(digit mid))first).
 pose(to_budget:=transitive _ _ _ _ (increasing 1200 G v)credit).
 pose(amt:=transitive _ _ _ _ kb(transitive _ _ _ _ (to_v 58 ltac:(lia))(transitive _ _ _ _ to_budget
 (transitive _ _ _ _ (increasing 347 G budget)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ all0))))))).
 pose(src:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))))).
 pose(bounds:=ArithmeticProjectedInputPrice.direct G F(r 0)(r 1)(r 2)(r 3)k u mf src amt(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ pt)))).
 pose proof(transitive _ _ _ _ bounds(ArithmeticProjectedInputPrice.offset_cost _ _ _ _ _ kb s0 s2))as ub;rewrite <-iterate_add in ub;exact ub.
Qed.

Lemma at_point G e mid stop grade v q K F T R budget r n k C D u V t B i X (Q:=at_model mid)(M:=dst F T R)
 (window:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(dep:derives G(age(r 0)k n))(pt:derives G(point Q F r n k C D u V))
 (seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))
 (rounds:derives G(Le i(Succ grade)))(go:produced G M q v n k u t i X):derives G X.
Proof.
 pose(ready:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(all0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(mf:=and_left _ _ _ all0). pose(credit:=ArithmeticFusedPathDeclarationProductRanks.credit rs).
 pose(inc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ ready). pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep).
 pose(germ:=and_right _ _ _ (and_right _ _ _ (ArithmeticFusedHiddenSweepWindow.stage window))).
 pose(bd:=ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.normal_limit_subst ArithmeticNeutralSquareHeights.original_normal G(seed mid)(digit mid)germ).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)bd)).
 pose(tt0:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 old)bd).
 pose(first:=start _ _ _ _ _ _ _ window).
 pose(to_v:=fun a (le:a<=384)=>transitive G _ _ _ (height_monotone a 384 le G(digit mid))first).
 pose(to_budget:=transitive _ _ _ _ (increasing 1200 G v)credit).
 pose(ub:=offset G e mid stop grade v q K F T R budget r n k C D u V t B window rs dep pt seed0 old).
 pose(data:=ArithmeticProjectedBinderBudget.data budget). pose(to_data:=transitive _ _ _ _ to_budget(increasing 307 G budget)).
 assert(cap:derives G(Le(ArithmeticPolynomialWorkerScope.capacity data)(ArithmeticTypingOffsetParameters.scope_bound F))).
 {eapply transitive;[apply ArithmeticProjectedBinderBudget.scope_price|exact(transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ all0))(ArithmeticTypingOffsetModels.source_scope_bound _ _ mf))]. }
 assert(su:sc G n u).
 {eexists;eexists;split;[exact(ArithmeticTypingOffsetModels.scope_original _ _ mf)|].
  exact(ArithmeticProjectedBinderOffsets.domain_scope G F data n u mf cap (transitive _ _ _ _ nn(transitive _ _ _ _ (to_v 58 ltac:(lia))to_data))
  (transitive _ _ _ _ ub(transitive _ _ _ _ (to_v 79 ltac:(lia))to_data))(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))). }
 assert(st:sc G(Succ n)t).
 {eexists;eexists;split;[exact(ArithmeticTypingOffsetModels.input_original _ _ mf)|
 exact(ArithmeticFixedOriginOperations.subject_scope _ _ _ _ _ _ mf(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc old))]. }
 pose(to79:=height_monotone 58 79 ltac:(lia)G(digit mid)).
 exact(raw_sweeps G e mid stop grade v q M n k u t i X window(ArithmeticFusedPathDeclarationProductRanks.normal rs)
 (transitive _ _ _ _ (increasing 3413 G v)(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.paid rs)))
 su st cut(transitive _ _ _ _ nn to79)ub(transitive _ _ _ _ tt0 to79)rounds go).
Qed.
End ArithmeticFusedHiddenRawHistory.
Print Assumptions ArithmeticFusedHiddenRawHistory.at_point.
