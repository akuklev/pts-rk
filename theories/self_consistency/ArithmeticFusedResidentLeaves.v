(** Reconstruct sorted leaves from a read in the actual destination.
    The variable case uses the corresponding branch of the original
    sorted lookup map; only the output value has a size restriction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticRankStampNodes
 ArithmeticCallBounds ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationProductRanks ArithmeticTypingContext
 ArithmeticFusedPathDeclarationVariableRank ArithmeticFusedPathDeclarationVariableChild ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicReachedSort ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetRoot ArithmeticGuardedReturnOccurrence ArithmeticTypedSourceTransfer
 ArithmeticCapturedBinderRows ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticParallelPassObservation
 ArithmeticTypingOffsetParameters ArithmeticNormalizedProgram ArithmeticBinderSkeletonGrammar.
Module ArithmeticFusedResidentLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation tag:=ArithmeticBinderSkeletonGrammar.leaf_tag. Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Opaque iterate.

Lemma at_point G Q K N F T R budget v r n k C D u V (flag:bool)a c x h y
 (M:=dst F T R)(rs:res G Q K N F T R budget v r)(site:derives G(scene Q F v r n k C D u))(pt:derives G(point Q F r n k C D u V))
 (source:derives G(ty Q(Succ n)C(unary(tag flag)a)(srt c)))(rd:derives G(row M n k u(unary(tag flag)a)x h y))
 (price:derives G(Le y(iterate 652 v))):derives G(ty M n D y(srt c)).
Proof.
 pose(ready:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mq:=and_left _ _ _ ready).
 pose(mm:=and_left _ _ _ (and_right _ _ _ ready)). pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
 pose(qs:=ArithmeticFusedPathDeclarationProductRanks.qsize rs). pose(inc:=ArithmeticFusedPathDeclarationProductRanks.incl rs).
 pose(bd:=fun i=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ i source)(and_right _ _ _ qs)).
 pose(nb:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (bd 0))(increasing 1200 G v)).
 pose(db:=ArithmeticFusedPathDeclarationProductWindow.tight _ _ _ _ (and_left _ _ _ site)(transitive _ _ _ _ (bd 1)(increasing 1150 G v))).
 pose(operand:=and_right _ _ _ (and_right _ _ _ pt)).
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)(and_left _ _ _ operand)).
 destruct flag.
 - eapply(ArithmeticFusedPathDeclarationVariableChild.physical_at G M M(iterate 1200 v)n C k u(unary TVar a)a(srt c)x h y D(srt c)mm mm
   (ArithmeticGuardedReturnOccurrence.same_model _ _ mm)(ArithmeticFusedPathDeclarationVariableChild.room _ _ _ _ room(reflexive _ _))nb db).
   + exact(transitive _ _ _ _ (bd 3)(increasing 1200 G v)).
   + exact(transitive _ _ _ _ price(height_monotone 652 1200 ltac:(lia)G v)).
   + exact(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ site))).
   + exact wf.
   + exact(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing _ inc source).
   + exact rd. + apply eq_reflexivity.
   + exact(ArithmeticFusedPathDeclarationVariableRank.sorted G Q M n C k u a c x h y D V mq mm inc(and_left _ _ _ (and_right _ _ _ pt))operand source).
 - pose(eq:=ArithmeticFusedSymbolicReachedSort.fixed _ _ _ _ _ _ _ _ _ _ mm rd(eq_reflexivity G(srt a))).
   exact(and_left _ _ _ (ArithmeticFusedPathDeclarationSortRanks.copy G Q M v n D(Succ n)C(srt a)a(srt c)y mq mm qs room nb db wf source(eq_reflexivity _ _)eq)).
Qed.
Theorem leaf G Q K N F T R budget v r n k C D u flag a c x h y (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(site:derives G(scene Q F v r n k C D u))
 (source:derives G(ty Q(Succ n)C(unary(tag flag)a)(srt c)))(rd:derives G(row M n k u(unary(tag flag)a)x h y))
 (price:derives G(Le y(iterate 652 v))):derives G(ty M n D y(srt c)).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ site)))|].
 intros J g V m pt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ site)as s;rewrite ArithmeticFusedOperandScene.scene_ren in s.
 pose proof(m _ source)as t;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticArgumentPruning.unary_rename in t.
 pose proof(m _ rd)as w;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in w.
 pose proof(m _ price)as p;cbn[rename_formula]in p;rewrite iterate_rename in p.
 exact(at_point J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(Oren g F)(rn g T)(rn g R)(rn g budget)(rn g v)(rr g r)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)V flag(rn g a)(rn g c)(rn g x)(rn g h)(rn g y)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs)s pt t w p).
Qed.
End ArithmeticFusedResidentLeaves.
Print Assumptions ArithmeticFusedResidentLeaves.leaf.
