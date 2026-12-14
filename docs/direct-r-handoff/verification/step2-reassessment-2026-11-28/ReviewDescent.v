From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource
 ArithmeticFusedOccurrenceCopyInterface ArithmeticDevelopedPhysicalOperandJoint.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Lemma both_deadlines G policy chart machine d old s r F pricing depth i j
 (site : ArithmeticUniformSweepSite.site G policy chart machine d
    (ArithmeticRankedRedexProgram.Application old) s (r 9))
 (frame : ArithmeticUniformSweepBetaSource.frame G chart old s d r F)
 (aligned : derives G (ArithmeticUniformSweepBetaSource.align s r))
 (reading : derives G (ArithmeticFusedOccurrenceCopyInterface.reading pricing depth
    (binary TLam (r 2) (r 3)) (r 4) i j)) :
 derives G (And (Le (Succ d) (s 0)) (Le (Succ i) (s 0))).
Proof.
  pose proof (ArithmeticDevelopedPhysicalOperandJoint.mark_from_alignment G chart d old s r F
    pricing depth i j frame aligned reading) as calibrated.
  pose proof (symmetry _ _ _ (ArithmeticUniformSweepSite.cap site)) as parent.
  apply and_intro; eapply right_equality; try exact parent.
  - apply reflexive.
  - apply ArithmeticSuccessorDeductions.successor_monotone. exact (and_right _ _ _ calibrated).
Qed.
Print Assumptions both_deadlines.

From PTSrk.SelfConsistency Require Import ArithmeticInductionSyntax ArithmeticPrefixRules.

(** The same course-of-values hypothesis supplies either child index.
    The bounded formula describing all admissible charts is still to be built. *)
Lemma both_prior_rows G A parent d i
  (prior : derives G (ArithmeticInductionSyntax.before A parent))
  (deadlines : derives G (And (Le (Succ d) parent) (Le (Succ i) parent))) :
  derives G (And (inst d A) (inst i A)).
Proof.
  apply and_intro.
  - apply (ArithmeticPrefixRules.use_row G A parent d prior).
    exact (and_left _ _ _ deadlines).
  - apply (ArithmeticPrefixRules.use_row G A parent i prior).
    exact (and_right _ _ _ deadlines).
Qed.
Print Assumptions both_prior_rows.

From PTSrk.SelfConsistency Require Import ArithmeticDevelopedBookedChart ArithmeticFusedSelectedQueryPolicy ArithmeticLogicalDeductions.
Module BookingPrefixTest.
Import ArithmeticFusedSelectedQueryPolicy.ArithmeticFusedSelectedQueryPolicy.
Definition empty_slots (_ : nat) := Zero.
Definition change_table (n : nat) := if Nat.eqb n 29 then Succ Zero else Zero.

Lemma same_booking_front :
  ArithmeticDevelopedBookedChart.front (wire empty_slots) =
  ArithmeticDevelopedBookedChart.front (wire change_table).
Proof. reflexivity. Qed.

(** A permission for one source template distinguishes two charts with
    identical booking slots. The differing slot is the source query table. *)
Lemma different_permissions G :
  derives G (And (certificate (Eq Zero Zero) empty_slots (wire empty_slots))
            (Not (certificate (Eq Zero Zero) empty_slots (wire change_table)))).
Proof.
  apply and_intro.
  - repeat first [apply and_intro | apply eq_reflexivity].
  - apply imp_intro.
    eapply imp_elim; [apply arithmetic, (successor_nonzero Zero) |].
    match goal with
    | |- derives (?cert :: ?rest)%list _ =>
        exact (and_left _ _ _ (ArithmeticLogicalDeductions.here rest cert))
    end.
Qed.
End BookingPrefixTest.
Print Assumptions BookingPrefixTest.same_booking_front.
Print Assumptions BookingPrefixTest.different_permissions.
