(** Any original variable-headed application whose variable misses the
    substitution cutoff obtains the actual argument read at the predecessor. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedTypingReadClock ArithmeticFusedBinderClassifierRows ArithmeticBinderSkeletonCertified
 ArithmeticDevelopedCompactPackage ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticTypingRowDescent
 ArithmeticFusedOperandScene ArithmeticBinderSkeletonGrammar ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeFixed ArithmeticDevelopedNeutralRows ArithmeticDevelopedTypingClockOffset ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticDevelopedReadTreeApplicationSource ArithmeticDevelopedReadTreeRigidLeaf ArithmeticDevelopedReadTreeNeutralApplication ArithmeticDevelopedReadTreeTypingHistory ArithmeticDevelopedReadTreeClock ArithmeticDevelopedReadTreeBudget ArithmeticTypedSourcePackets ArithmeticArgumentPruning ArithmeticCheckerFacts ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters.
Module ArithmeticDevelopedReadTreeMissedCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation it:=iterate. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation leaf:=ArithmeticBinderSkeletonGrammar.leaf_tag. Local Opaque iterate.
Local Abbreviation vt:=(unary TVar). Local Abbreviation app:=(binary TApp).
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation tick:=ArithmeticDevelopedReadTreeClock.line.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation room:=ArithmeticDevelopedReadTreeNeutralApplication.room.
Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base.
Theorem variable G Q K F T R b v r j n k E D u c A (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(state:derives G(input Q M F v r(cap Q)j n k E D u(vt c)A))(miss:derives G(Not(num K c k))):
 derives G(result false K v n k u(vt c)).
Proof.
 pose(bound:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize res)).
 pose(old:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state)));pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
 pose(nn:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed))bound).
 assert(small:derives G(Le(vt c)v))by exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed)bound).
 eapply(ArithmeticDevelopedReadTreeTypingHistory.with_raw G Q K F T R b v r j n k E D u(vt c)A v _ res state bound).
 intros J f raw more data;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,ArithmeticArgumentPruning.unary_rename.
 rewrite iterate_rename,ArithmeticArgumentPruning.unary_rename in data.
 eapply(ArithmeticDevelopedReadTreeRigidLeaf.variable J(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(rn f c)raw).
 - lift more (ArithmeticFusedPathDeclarationProductRanks.compact res) conditions_rename.
 - lift more fund ArithmeticDevelopedCompactPackage.funded_ren.
 - exact(more _ nn).
 - pose proof(more _ small)as z;cbn[rename_formula]in z;rewrite ArithmeticArgumentPruning.unary_rename in z;exact z.
 - exact data.
 - pose proof(more _ miss)as no;unfold Not,num in no;cbn[rename_formula]in no;rewrite fact_rename in no;exact no.
Qed.
Theorem application G full Q K F T R b v r j n k E D u c a W (M:=dst F T R)
 (res:sup G Q K M F T R b v r)(fund:derives G(paid v K))(previous:derives G(tick Q K M F v r(cap Q)j))
 (point:derives G(input Q M F v r(cap Q)(Succ j)n k E D u(app(vt c)a)W))(miss:derives G(Not(num K c k))):
 derives G(result full K v n k u(app(vt c)a)).
Proof.
 eapply(ArithmeticDevelopedReadTreeApplicationSource.children G Q K F T R b v r j n k E D u(vt c)a W _ res fund previous point).
 intros J f U V more space left right paidarg.
 rewrite ArithmeticDevelopedReadTreeWitness.result_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticArgumentPruning.unary_rename in left,space.
 eapply ArithmeticDevelopedReadTreeNeutralApplication.join;[exact space| |exact paidarg].
 eapply(variable J(rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(rn f c)(binary TPi U V)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)).
 - lift more fund ArithmeticDevelopedCompactPackage.funded_ren.
 - exact left.
 - pose proof(more _ miss)as no;unfold Not,num in no;cbn[rename_formula]in no;rewrite fact_rename in no;exact no.
Qed.
End ArithmeticDevelopedReadTreeMissedCall.
Print Assumptions ArithmeticDevelopedReadTreeMissedCall.application.
