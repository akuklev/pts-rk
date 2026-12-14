(** Two internal layers of the actual contractum induction require no
    operator policy, even when the selected operand contains more lambdas. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData
 ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampProgram ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticOffsetSubstitutionSetup
 ArithmeticOccurrenceCopyDescent ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyTreeView ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyActiveChildren
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyPrices ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyNodes
 ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyRootedSite ArithmeticFusedOccurrenceCopyRootedChildren ArithmeticFusedOccurrenceCopyRootedBinder ArithmeticFusedOccurrenceCopyCanonicalBinders ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyActiveNodes ArithmeticFusedOccurrenceCopyActivePrices ArithmeticFusedOccurrenceCopyActiveBinder ArithmeticFusedOccurrenceCopyShiftLayer
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOccurrenceCopyRootedLayer ArithmeticFusedOccurrenceCopyRootedMatch
 ArithmeticFusedOccurrenceCopyActiveRoutes ArithmeticFusedOccurrenceCopyShiftSelected ArithmeticFusedOccurrenceCopyShiftReconstruction
 ArithmeticFusedOccurrenceCopyShiftClosure ArithmeticFusedOccurrenceCopyMatch ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedSelectedOperandLookup ArithmeticDevelopedFilteredDeadline
 ArithmeticUniformSweepProvenance ArithmeticFusedOccurrenceCopyOperatorCases EAProofTactics.
Module ArithmeticDevelopedClassifierLayers.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases EAProofTactics.ProjectGet.
Local Abbreviation grant := (ArithmeticDevelopedFilteredDeadline.grant ArithmeticFusedSelectedOperandLookup.motive).
Local Abbreviation Q := (ArithmeticFusedOccurrenceCopyShiftQuery.motive grant).
Local Abbreviation frame := ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation shape := ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation cm := ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation pars := ArithmeticUniformRankedNodes.pars.
Local Abbreviation goal := ArithmeticFusedOccurrenceCopyRootedLayer.goal.
Local Abbreviation location := ArithmeticFusedOccurrenceCopyActiveLayer.location.
Local Abbreviation addr := ArithmeticFusedOccurrenceCopyRootedLayer.at_site.
Local Abbreviation rooms := ArithmeticFusedOccurrenceCopyRootedChildren.rooms.
Local Abbreviation model p Z := (ArithmeticFusedOccurrenceCopyPosition.model
 (ArithmeticFusedOccurrenceCopyPosition.size (ArithmeticUniformStampObservers.rank_size p)) Z).
Theorem picked_subtree G policy p cb s r old d L b v z w
 (F:frame G p old s d r L)
 (V:derives G(ArithmeticUniformSweepProvenance.call (ArithmeticFusedOccurrenceCopyPolicy.observed Q policy) p d old s r))
 (M:derives G(cm cb))(top:derives G(ArithmeticFusedOccurrenceCopyShiftReconstruction.current p b v z))
 (stored:derives G(ArithmeticFusedOccurrenceCopyActiveRoutes.site Q p cb L s r b v z w))
 (hit:derives G(ArithmeticFusedOccurrenceCopyChoice.picked cb(w 8)(w 0))):
 derives G(ArithmeticFusedOccurrenceCopyTreeLive.good Q p(z 1)(source(shape b v)z)(stamp(shape b v)z)).
Proof.
 rewrite ArithmeticFusedOccurrenceCopyMatch.describe in stored.
 pose(mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 eapply (ArithmeticFusedOccurrenceCopyShiftSelected.selected G Q (ArithmeticFusedOccurrenceCopyPolicy.gate policy)
   p old s r L cb d(w 8)(z 1)(w 5)(w 6)(w 7)(w 0)(w 1)(source(shape b v)z)(stamp(shape b v)z)(z 0)(grade(shape b v)z)(flag(shape b v))).
 exact F. exact V. exact M. get stored. get stored. exact hit. exact top.
 apply ArithmeticFusedOccurrenceCopyShiftClosure.at_offset;[exact mm|eapply and_left;exact(ArithmeticUniformSweepBetaSource.family _ _ _ _ _ _ _ F)].
Qed.
Theorem kept_binder G p cb L s r old d v z f x j i fl xl cap fg fh xg xh k y l g Z basis a
 (F:frame G p old s d r L)(M:derives G(cm cb))(bank:derives G(model p Z))(room:rooms G p basis)
 (loc:location G Q p cb L s r true v z f x j i fl xl cap fg fh xg xh k y l g)
 (pos:derives G(addr Z p basis a k true v f x j i fl xl z)):derives G(goal Q p cb L s r Z basis true v z).
Proof.
 assert(H:ArithmeticFusedOccurrenceCopyActiveLayer.route G Q p true v z f x j i fl xl xg).
 { destruct v;[eapply ArithmeticFusedOccurrenceCopyCanonicalBinders.copy;[exact F|exact M|exact loc]|exact tt]. }
 pose(header:=and_right _ _ _ (ArithmeticFusedOccurrenceCopyActiveLayer.kept G Q p old s r L cb d true v z f x j i fl xl cap fg fh xg xh k y l g F M loc H)).
 destruct loc as [rt kids tree left right on mark act].
 pose(D:=ArithmeticFusedOccurrenceCopyRootedBinder.binder G Q p old s r L cb d(z 1)k y l g v f x j i fl xl(z 2)(z 3)
  (grade(shape true v)z)(z 10)(z 4)(z 5)cap fg fh xg xh(z 0)(z 7)(z 9)Z basis a bank room ltac:(destruct v;exact pos)
  F M on ltac:(destruct v;exact tree) left right ltac:(destruct v;exact(snd kids)) ltac:(destruct v;exact mark) ltac:(destruct v;exact act)).
 apply and_intro;[apply and_intro;apply or_right;[eapply and_left|eapply and_right];exact D|exact header].
Qed.
End ArithmeticDevelopedClassifierLayers.
Print Assumptions ArithmeticDevelopedClassifierLayers.picked_subtree.
Print Assumptions ArithmeticDevelopedClassifierLayers.kept_binder.
