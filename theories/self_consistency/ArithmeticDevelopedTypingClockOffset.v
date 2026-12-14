(** Every shifted replacement in an observed original context has a
    bound determined by the original root and current depth. The same
    cap works again after crossing another binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds
 ArithmeticFusedOperandScene ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationProductRanks ArithmeticProjectedInputPrice ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters.
Module ArithmeticDevelopedTypingClockOffset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Definition cap Q:=iterate 21(normal_bound Q).
Lemma cap_ren Q f:rn f(cap Q)=cap(rm f Q).
Proof. apply iterate_rename. Qed.
Local Opaque iterate.
Lemma at_point G Q K F T R budget v r n k E D u V t B
 (res:sup G Q K(dst F T R)F T R budget v r)(depth:derives G(ArithmeticFusedSymbolicVariableDepth.depth(r 0)k n))
 (pt:derives G(point Q F r n k E D u V))(root:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)E t B)):
 derives G(Le u(cap Q)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose(all0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))).
 pose(ready:=and_left _ _ _ all0).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ depth).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 old)).
 pose(kk:=transitive _ _ _ _ cut nn).
 pose(room:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(large:=transitive _ _ _ _ (increasing 1200 G v)(ArithmeticFusedPathDeclarationProductRanks.credit res)).
 pose(amt:=transitive _ _ _ _ kk(transitive _ _ _ _ room(transitive _ _ _ _ large
   (transitive _ _ _ _ (increasing 347 G budget)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ all0))))))).
 pose(src:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))))))).
 eapply transitive;[exact(ArithmeticProjectedInputPrice.direct G F(r 0)(r 1)(r 2)(r 3)k u ready src amt(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ pt))))|].
 exact(ArithmeticProjectedInputPrice.offset_cost G k(r 0)(r 2)(normal_bound Q)kk(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 root)(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 root)).
Qed.
Theorem at_scene G Q K F T R budget v r n k E D u t B
 (res:sup G Q K(dst F T R)F T R budget v r)(site:derives G(scene Q F v r n k E D u))
 (root:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(old:derives G(ty Q(Succ n)E t B)):derives G(Le u(cap Q)).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ site)))|].
 intros J f V more pt;cbn[rename_formula];rewrite cap_ren.
 pose(dep:=and_left _ _ _ (and_right _ _ _ site)).
 eapply(at_point J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)V(rn f t)(rn f B)).
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 - exact(more _ dep).
 - exact pt.
 - pose proof(more _ root)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in h;exact h.
 - pose proof(more _ old)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in h;exact h.
Qed.
End ArithmeticDevelopedTypingClockOffset.
Print Assumptions ArithmeticDevelopedTypingClockOffset.at_scene.
