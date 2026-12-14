(** Reconstruct the erased shift in the fixed base from a separately obtained
    erasure of the chosen full shifted operand. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticCallArguments ArithmeticOrderDeductions ArithmeticLogicalDeductions.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import RawWrites Frame Geometry Donor DonorRows Links.
From ManuscriptErasureSubstitute Require DonorCheck.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.

Theorem from_codes G D e n k u w u' y (F:derives G(frame e))
 (old:derives G(live D e n k u w))(full:derives G(shifted(e 3)(e 4)u u'))
 (new:derives G(live D e(Succ n)(Succ k)u' y)):
 derives G(next D e n k w u').
Proof.
 pose(sw:=and_left _ _ _(and_right _ _ _ old)).
 eapply(Links.zero_shift _ _ _ _ _ _ _ _ (get _ _ seed_raw F)(get _ _ answer_raw F)(get _ _ shift_total F)sw).
 intros J f z mv candidate;rewrite next_ren.
 pose proof(mv _ F)as paid;rewrite frame_ren in paid.
 pose(a:=Frame.mapped(rn f)e).
 pose proof(mv _ old)as l;pose proof(mv _ new)as r;rewrite live_ren in l,r.
 pose proof(mv _ full)as s;unfold shifted,original in s;rewrite fact_rename in s.
 pose(fw:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (Geometry.raw_size J a 6 paid)
  (get _ _ source_raw paid)(get _ _ target_raw paid)s).
 pose(cw:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (grow J a 2 6 ltac:(lia)paid)
  (get _ _ answer_raw paid)(get _ _ target_raw paid)candidate).
 pose(eq:=DonorCheck.compare _ _ _ _ _ _ _ _ _ _ _ (get _ _ target_raw paid)(get _ _ target_six paid)
  (and_left _ _ _(and_right _ _ _(and_right _ _ _ l)))fw(and_left _ _ _(and_right _ _ _(and_right _ _ _ r)))cw).
 apply(Donor.put _ _ _ _ _ _ _ (rn f y));[|exact r].
 eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity|exact eq|].
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (get _ _ answer_base paid)
   (get _ _ answer_raw paid)(get _ _ base_raw paid)candidate).
Qed.
Print Assumptions from_codes.
