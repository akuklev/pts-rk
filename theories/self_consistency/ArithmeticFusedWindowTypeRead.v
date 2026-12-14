(** Read the hidden classifier of an actual original typing in the compact
    checker. A substitution of the classifier need not itself be a source
    typing premise. Its scope and its size follow from the original typing. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticSourceLocations ArithmeticFusedHiddenSweepWindow
 ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticProjectedRawInput
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOperandScene
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters
 ArithmeticCapturedBinderRows ArithmeticFusedMarkedFundedGrades ArithmeticBinderSkeletonCertified ArithmeticClauseFormula
 ArithmeticTypedSourcePackets ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticFusedSymbolicVariableDepth ArithmeticFusedHiddenRawHistory
 ArithmeticFusedZeroBinderPrice ArithmeticTypedModelSyntax ArithmeticNeutralSquareHeights ArithmeticCallBounds
 ArithmeticRankStampNodes ArithmeticFusedRetainedPaidReturn ArithmeticNormalizedProgram ArithmeticTypingOffsetModels ArithmeticTypingOffsetTypeScope
 ArithmeticTypedSourceTransfer ArithmeticFusedSymbolicFreshLookup ArithmeticFusedBinderClassifierRows
 ArithmeticHereditaryNormalSyntax ArithmeticFusedHiddenFactorHistories ArithmeticFusedPathDeclarationRawPrice
 ArithmeticFusedHiddenFactorRead.
Module ArithmeticFusedWindowTypeRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation raw M k u t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]).
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Opaque iterate.
Local Abbreviation observed:=ArithmeticFusedMarkedFundedGrades.observed. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.

Definition result K n k u t:=ArithmeticBoundedQuantifierBlocks.exists_block 3(normal_bound K)
 (row(up_parameters 3 K)(up 3 n)(up 3 k)(up 3 u)(up 3 t)(Var 2)(Var 1)(Var 0)).
Lemma result_ren K n k u t f:rename_formula f(result K n k u t)=result(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f t).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticCapturedBinderRows.row_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Local Lemma row_sub K n k u t x h y g:subst_formula g(row K n k u t x h y)=row(subst_parameters g K)(subst_term g n)(subst_term g k)(subst_term g u)(subst_term g t)(subst_term g x)(subst_term g h)(subst_term g y).
Proof. unfold row,ArithmeticCapturedBinderRows.row;cbn[subst_formula];rewrite fact_subst,ArithmeticTypedSourcePackets.read_subst;reflexivity. Qed.
Lemma pack G K n k u t x h y (r:derives G(row K n k u t x h y)):derives G(result K n k u t).
Proof.
 pose(bd:=fun j=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ j(and_right _ _ _ r)).
 eapply(ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>nth i[y;h;x]Zero)).
 - intros [|[|[|i]]] idx;try lia;[exact(bd 3)|exact(bd 2)|exact(bd 1)].
 - rewrite row_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact r.
Qed.
Lemma use G K n k u t X (r:derives G(result K n k u t))
 (use0:forall J g x h y,mv G J g->derives J(row(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g t)x h y)->derives J(rename_formula g X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact r];unfold ArithmeticQuantifierBlocks.raise;eapply(use0 _ _ (Var 2)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.

Record physical G grade n k u t := Physical {
 original_size:term; original_table:term; image:term; passes:nat->term; observer:parameters; endpoint:term; rounds:term;
 model0:derives G(model original_size original_table(Succ original_size));
 image0:derives G(fact original_table(Succ original_size)Substitute[k;u;t;image]);
 time0:derives G(Le rounds(Succ grade)); terminal0:derives G(observed passes observer n image endpoint rounds)
}.
Definition evidence G Q grade n k u t:Type:=(derives G(pure(normal_bound Q)t)+physical G grade n k u t)%type.
Lemma later G Q grade n k u t J f (m:mv G J f)(proof:evidence G Q grade n k u t):evidence J(rename_parameters f Q)(rn f grade)(rn f n)(rn f k)(rn f u)(rn f t).
Proof. destruct proof as [tree|[W R x p N y i mw raw0 cost last]];[left;lift m tree ArithmeticBinderSkeletonCertified.pure_rename|right].
 eapply(Physical J(rn f grade)(rn f n)(rn f k)(rn f u)(rn f t)(rn f W)(rn f R)(rn f x)(rr f p)(rename_parameters f N)(rn f y)(rn f i));
 [lift m mw model_rename|lift m raw0 fact_rename|exact(m _ cost)|lift m last ArithmeticFusedMarkedFundedGrades.observed_ren]. Qed.

Lemma at_point G e mid stop grade v q K F T R budget r n k C D u V t B (Q:=at_model mid)(M:=dst F T R)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u V))
 (seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))(seen:evidence G Q grade n k u B):
 derives G(result K n k u B).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal rs).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs). pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(dep:=and_left _ _ _ (and_right _ _ _ loc)). pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ dep).
 pose(ub:=ArithmeticFusedHiddenRawHistory.offset G e mid stop grade v q K F T R budget r n k C D u V t B w rs dep pt seed0 old).
 pose(germ:=and_right _ _ _ (and_right _ _ _ (ArithmeticFusedHiddenSweepWindow.stage w))).
 pose(bd:=ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticTypedModelSyntax.normal_limit_subst ArithmeticNeutralSquareHeights.original_normal G(seed mid)(digit mid)germ).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)bd)).
 pose(bt:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 old). pose(above:=height_monotone 58 82 ltac:(lia)G(digit mid)).
 pose(first:=transitive _ _ _ _ (height_monotone 82 384 ltac:(lia)G(digit mid))(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ w)).
 pose(nn0:=transitive _ _ _ _ nn above). pose(ub0:=transitive _ _ _ _ ub(height_monotone 79 82 ltac:(lia)G(digit mid))).
 pose(bt0:=transitive _ _ _ _ bt(transitive _ _ _ _ bd above)). pose(normal:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt))).
 pose(su:=ArithmeticFusedRetainedPaidReturn.scope G M v n u mm(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.paid rs))
 (transitive _ _ _ _ nn0(transitive _ _ _ _ first(increasing 652 G v)))(transitive _ _ _ _ ub0(transitive _ _ _ _ first(increasing 652 G v)))normal).
 assert(st:sc G(Succ n)B).
 {eexists;eexists;split;[exact(ArithmeticTypingOffsetModels.input_original _ _ mf)|].
  exact(ArithmeticTypingOffsetTypeScope.derive G F(Succ n)C t B mf(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ (ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ cfg)old)). }
 destruct seen as [tree|[W O x p N y i mw raw0 time0 last]].
 - eapply(ArithmeticProjectedRawInput.observe G v n k u B _ su st cut(transitive _ _ _ _ nn0 first)(transitive _ _ _ _ ub0 first)(transitive _ _ _ _ bt0 first)).
   intros J g x m actual;rewrite result_ren.
   pose(price:=height_monotone 306 1077 ltac:(lia)G v).
   eapply(ArithmeticFusedBinderClassifierRows.at_value J(rename_parameters g K)(rename_parameters g M)(rn g(normal_bound Q))(rn g v)(rn g n)(rn g k)(rn g u)(rn g B)x _);
   [lift m mk conditions_rename|lift m mm conditions_rename|lift m normal ArithmeticHereditaryNormalSyntax.normal_rename|exact(m _ bt)|lift m tree ArithmeticBinderSkeletonCertified.pure_rename|
   exact(m _ cut)|exact(m _ (transitive _ _ _ _ nn0 first))|exact(m _ (transitive _ _ _ _ bt0 first))|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m st)|exact actual| | |].
   + pose proof(m _ (transitive _ _ _ _ price bs))as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
   + pose proof(m _ (transitive _ _ _ _ price bn))as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
   + intros L h x0 d more r0;rewrite result_ren;eapply pack;exact r0.
 - pose(input:=ArithmeticFusedHiddenFactorHistories.named G e mid stop grade v q W O n k u B x w mw raw0 cut su st nn0 ub0 bt0).
   assert(rawK:derives G(raw K k u B x)).
   {eapply(ArithmeticFusedPathDeclarationRawPrice.named G v(syntax_bound K)(syntax_table K)n k u B x(original_model _ _ mk)
    (transitive _ _ _ _ (height_monotone 153 1077 ltac:(lia)G v)bs)cut su st(transitive _ _ _ _ nn0 first)(transitive _ _ _ _ ub0 first)(transitive _ _ _ _ bt0 first)).
    exists W,O;split;assumption. }
   pose(rd:=ArithmeticFusedMarkedFundedGrades.read_at G e mid stop grade v q p N n x y i K w input time0 last mk bs bn).
   eapply(ArithmeticFusedHiddenFactorRead.use _ _ _ _ _ _ _ rd);intros J g h m rr0;rewrite result_ren;eapply pack;apply and_intro;[lift m rawK fact_rename|exact rr0].
Qed.
Theorem classifier G e mid stop grade v q K F T R budget r n k C D u t B (Q:=at_model mid)(M:=dst F T R)
 (w:win G e mid stop grade v q)(rs:res G Q K M F T R budget v r)(loc:derives G(site Q F v r n k C D u))
 (seed0:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)C t B))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))(seen:evidence G Q grade n k u B):
 derives G(result K n k u B).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g V m pt;rewrite result_ren.
 eapply(at_point J(rr g e)(moved g mid)(moved g stop)(rn g grade)(rn g v)(rr g q)(rename_parameters g K)(Oren g F)(rn g T)(rn g R)(rn g budget)(rr g r)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)V(rn g t)(rn g B)(ArithmeticFusedHiddenSweepWindow.later _ _ _ _ _ _ _ _ _ m w)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)ltac:(lift m loc ArithmeticFusedOperandScene.scene_ren)pt);
 [lift m seed0 ArithmeticTypedEnvironmentSyntax.typing_rename|lift m old ArithmeticTypedEnvironmentSyntax.typing_rename|
 pose proof(m _ bs)as h;cbn[rename_formula]in h;rewrite iterate_rename in h;exact h|pose proof(m _ bn)as h;cbn[rename_formula]in h;rewrite iterate_rename in h;exact h|exact(later _ _ _ _ _ _ _ _ _ m seen)].
Qed.
End ArithmeticFusedWindowTypeRead.
Print Assumptions ArithmeticFusedWindowTypeRead.classifier.
