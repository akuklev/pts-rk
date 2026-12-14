(** The accepted binary pays for the source slots. Each independently
    accepted original tree pays for the comparison slots from its own address. *)
From Stdlib Require Import List Lia.
From ManuscriptPassSize Require RankReserve SourcePhases SourceSlots RankWindow PhaseDigit.
From ManuscriptGeneratedComparison Require Conversion.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptUntaggedEquality Require SourceDigit.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceRankedRootReserve ArithmeticTypedSourceTreeViews
 ArithmeticCutTreeBudget ArithmeticCutCubicHeight ArithmeticNumeralDeductions ArithmeticHalvingOrder ArithmeticHalvingDeductions
 ArithmeticBinaryLength ArithmeticCallBounds ArithmeticPairDeductions ArithmeticTreeCodeWorkspace
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticAdditionCancellation ArithmeticAdditionAssociativity
 ArithmeticMultiplicationOrder ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation half := ArithmeticHalvingDeductions.half.
Local Abbreviation cube := ArithmeticTypedSourceRankedRootReserve.full.
Local Abbreviation le G n m := (derives G(Le n m)).

Lemma span G W R s c t l H i p j (raw:derives G(model W R(Succ W)))
 (root:derives G(ArithmeticTypedSourceTreeViews.root_point W R s c t l))
 (tree:derives G(fact R(Succ W)Tree[p;j])) (high:derives G(half W H))(quarter:derives G(half H i)):
 le G (Add i(RankReserve.span l p)) H.
Proof.
 pose proof (ArithmeticCutTreeBudget.length_bound _ _ _ _ _ _ _ raw root) as L.
 assert (large:le G(numeral 64)l) by
  (eapply transitive;[apply (ArithmeticNumeralDeductions.order 76 64);lia|exact L]).
 assert (two:le G(numeral 2)(Succ l)) by
  (apply successor_right;eapply transitive;[apply(ArithmeticNumeralDeductions.order 64 2);lia|exact large]).
 pose(binary:=and_left _ _ _ root).
 pose(bits:=and_right _ _ _ (ArithmeticBinaryLength.binary_lower _ _ _ _ _ _ raw binary)).
 assert (trace:le G(Add s s) W).
 { eapply transitive;[|exact(ArithmeticDiscreteOrder.reflects _ _ _(and_left _ _ _ binary))].
   eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
   eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
   apply ArithmeticTreeCodeWorkspace.double_left. }
 assert (ph:le G s H) by (apply ArithmeticHalvingOrder.double_cancel;
   eapply transitive;[exact trace|apply ArithmeticHalvingOrder.upper,high]).
 assert (small:le G(ArithmeticCutCubicHeight.height l)i) by
  (eapply ArithmeticCutCubicHeight.below_half;[exact large|eapply transitive;[exact bits|exact ph]|exact quarter]).
 pose(eight:=ArithmeticTypedSourceRankedRootReserve.eight _ _ _ _ _ raw tree).
 assert (four:le G(Add(Add(cube p)(cube p))(Add(cube p)(cube p)))H) by
   (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact eight|apply ArithmeticHalvingOrder.upper,high]).
 eapply transitive;[|exact(ArithmeticHalvingOrder.lower _ _ _ quarter)].
 apply ArithmeticAdditionOrder.right_monotone,RankReserve.joint.
 - eapply transitive;[apply RankReserve.doubled_source,two|exact small].
 - apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact four|apply ArithmeticHalvingOrder.upper,quarter].
Qed.

Lemma comparison_slots G i l p (large:le G(numeral 1024)p):
 le G(SourcePhases.typing_base i l p)(Add i(RankReserve.span l p)).
Proof.
 pose(padded:=SourcePhases.slot_count _ _ large).
 pose(double:=ArithmeticSuccessorDeductions.successor_monotone _ _ _(ArithmeticAdditionCancellation.extend_right G p p)).
 pose(mid:=successor_right _ _ _(reflexive G(Succ(Add p p)))).
 pose(a:=transitive _ _ _ _ double (transitive _ _ _ _ mid padded)).
 pose(b:=transitive _ _ _ _ mid padded).
 pose(one:=ArithmeticSuccessorDeductions.successor_monotone _ _ _(zero G p)).
 pose(total:=SourcePhases.reserve G p (Succ p)(Succ(Add p p))(Succ p)Zero large a b a(transitive _ _ _ _ one a)).
 unfold SourcePhases.typing_base,SourcePhases.comparison,SourcePhases.compare_base,SourceSlots.source.
 do 2 (eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|]).
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone.
 eapply transitive;[|exact total]. apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionCancellation.extend_right.
Qed.

Definition halves (t:nat->term) := And (half(t 20)(t 11))(half(t 11)(t 15)).

Theorem covers G e p j k (entry:derives G(TraceEntry.entry e))
 (paid:derives G(halves e))(tree:derives G(fact(e 21)(Succ(e 20))Tree[p;j]))
 (known:le G k(e 8)): le G(Conversion.index e(Add p k))(e 11).
Proof.
 pose(frame:=and_left _ _ _ entry).
 pose(raw:=and_left _ _ _ frame).
 pose(root:=and_left _ _ _(and_right _ _ _ frame)).
 pose(reserve:=span _ _ _ _ _ _ _ _ _ _ _ raw root tree (and_left _ _ _ paid)(and_right _ _ _ paid)).
 pose(floor:=SourcePhases.root_floor _ _ _ _ _ raw tree).
 eapply or_elim;[apply(ArithmeticDiscreteOrder.compare G p(e 8))| |].
 - eapply PhaseDigit.comparison_fits;[apply under;exact frame|].
   apply ArithmeticAdditionOrder.monotone;[apply here|apply under,known].
 - pose(larger:=ArithmeticCallBounds.forget_successor _ _ _(here G (Le(Succ(e 8))p))).
   eapply transitive;[|apply under;exact reserve].
   eapply transitive;[|apply comparison_slots,under,floor].
   apply ArithmeticAdditionOrder.monotone.
   + apply SourceDigit.monotone,ArithmeticSuccessorDeductions.successor_monotone,larger.
   + apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone.
     apply ArithmeticAdditionOrder.right_monotone. eapply transitive;[apply under,known|exact larger].
Qed.
Print Assumptions covers.
