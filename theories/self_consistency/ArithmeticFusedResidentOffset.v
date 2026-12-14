(** The substitution at any child scene is a single offset of the
    original operand. Its bound depends on the seed, even when the
    source occurrence is under arbitrarily many retained binders. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedPathDeclarationProductRanks ArithmeticProjectedInputPrice ArithmeticProjectedBinderBudget ArithmeticTypingOffsetParameters
 ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticProjectedBinderOffsets ArithmeticTypingOffsetOrigin ArithmeticSelectedDeclarationTransport.
Module ArithmeticFusedResidentOffset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rs:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation rn:=rename_term.
Local Opaque iterate.
Lemma at_point G Q K N F T R budget v r n k C D u V
 (res:rs G Q K N F T R budget v r)(age:derives G(depth(r 0)k n))(pt:derives G(point Q F r n k C D u V))
 (nn:derives G(Le n v))(seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3))):derives G(Le u(iterate 21 v)).
Proof.
 pose(ready:=ArithmeticFusedPathDeclarationProductRanks.ready res). pose(small:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(all0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(bk:=transitive _ _ _ _ (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age)nn).
 pose(src:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))))).
 pose(bound:=transitive _ _ _ _ bk(transitive _ _ _ _ (increasing 1200 G v)(ArithmeticFusedPathDeclarationProductRanks.credit res))).
 pose(amt:=transitive _ _ _ _ bound(transitive _ _ _ _ (increasing 347 G budget)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ all0))))).
 eapply transitive;[exact(ArithmeticProjectedInputPrice.direct G F(r 0)(r 1)(r 2)(r 3)k u(and_left _ _ _ all0)src amt(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ pt))))|].
 apply ArithmeticProjectedInputPrice.offset_cost;[exact bk|exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 seed)small)|
 exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 seed)small)].
Qed.
Theorem bound G Q K N F T R budget v r n k C D u (res:rs G Q K N F T R budget v r)
 (place:derives G(scene Q F v r n k C D u))(nn:derives G(Le n v))(seed:derives G(ty Q(r 0)(r 1)(r 2)(r 3))):
 derives G(Le u(iterate 21 v)).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ place)))|].
 intros J f V m pt;cbn[rename_formula];rewrite iterate_rename.
 pose proof(m _ place)as site;rewrite ArithmeticFusedOperandScene.scene_ren in site.
 eapply at_point;[exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)|exact(and_left _ _ _ (and_right _ _ _ site))|
 exact pt|exact(m _ nn)|pose proof(m _ seed)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in h;exact h].
Qed.
End ArithmeticFusedResidentOffset.
Print Assumptions ArithmeticFusedResidentOffset.bound.
