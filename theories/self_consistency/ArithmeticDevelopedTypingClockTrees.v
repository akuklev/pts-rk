(** Application-free original terms satisfy the compact-read induction
    at every typing index and every valid binder depth. The source limit
    on the replacement is the one in the induction statement. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedTypingReadClock ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified
 ArithmeticFusedWindowTypeRead ArithmeticDevelopedCompactPackage ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticTypingRowDescent
 ArithmeticFusedOperandScene ArithmeticBinderSkeletonGrammar ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticNormalConstructors.
Module ArithmeticDevelopedTypingClockTrees.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rm:=rename_parameters. Local Abbreviation rn:=rename_term. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation result:=ArithmeticFusedWindowTypeRead.result.
Local Abbreviation leaf:=ArithmeticBinderSkeletonGrammar.leaf_tag. Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem tree G Q K F T R b v r cap j n k E D u t A (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(limit:derives G(Le cap v))
 (state:derives G(input Q M F v r cap j n k E D u t A))(grammar:derives G(pure(normal_bound Q)t)):
 derives G(result K n k u t).
Proof.
 pose(site:=and_left _ _ _ state).
 pose(seen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ seen)).
 pose(normal:=and_right _ _ _ (and_left _ _ _ seen)).
 pose(small:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(size:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 assert(replacement:derives G(nf M n u)).
 { eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ site)))|].
   intros J f B move pt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt))). }
 eapply(ArithmeticFusedBinderClassifierRows.fixed G K M M(normal_bound Q)v n k u t _ mk mm mm replacement normal size grammar
  (ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ site)))
  (transitive _ _ _ _ nn small)(transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ state))limit)(transitive _ _ _ _ size small)).
 - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 306 850);lia|exact(and_left _ _ _ fund)].
 - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 306 850);lia|exact(and_right _ _ _ fund)].
 - intros J f y h more row;rewrite ArithmeticFusedWindowTypeRead.result_ren;eapply ArithmeticFusedWindowTypeRead.pack;exact row.
Qed.
Theorem at_leaf G Q K F T R b v r cap j n k E D u tag a A (M:=dst F T R)(t:=unary(leaf tag)a)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(limit:derives G(Le cap v))
 (state:derives G(input Q M F v r cap j n k E D u t A)):
 derives G(result K n k u t).
Proof.
 eapply(tree G Q K F T R b v r cap j n k E D u t A res fund limit state).
 apply ArithmeticBinderSkeletonCertified.leaf.
 pose(seen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ (and_left _ _ _ seen)))|].
 apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound.
Qed.
End ArithmeticDevelopedTypingClockTrees.
Print Assumptions ArithmeticDevelopedTypingClockTrees.at_leaf.
