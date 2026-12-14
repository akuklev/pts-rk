(** Quote a closed clash at the canonical tagged Bottom and grade one.
    Both widths and the complete finite degree schedule are supplied here. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticTermTowerBounds.
From Interpretation_of_R Require DirectRKernel DirectRLogic.
From Interpretation_of_R.functional Require DirectRCodes.
From ManuscriptWeakHead Require HereditaryEvaluation.
From ManuscriptRoundPropagation Require Receiver Room.
From Pi1Limits Require Import FixedDegreeQuoteRoom FixedDegreeQuoteNumeral.
From Pi1Limits Require FixedDegreeQuote FixedDegreeQuoteRanks FixedDegreeQuoteTyping FixedDegreeBottom.
From PTSHw Require HWDeduction HWArithmetic.
From Hw Require Theories.
Import ListNotations.
Unset Implicit Arguments.

Definition bottom_tag : FixedDegreeQuoteRanks.tagged ε DirectRCodes.Codes.Bottom HereditaryEvaluation.bottom.
Proof.
 apply FixedDegreeQuoteRanks.product_tag.
 - apply DirectRKernel.Core.tU.
 - exact (DirectRKernel.Core.tV _ fzero).
 - constructor.
 - constructor.
Qed.

Definition reject_row {s} (j:judgment empty s HereditaryEvaluation.bottom 1) : derives nil Bot.
Proof.
 set (d:=FixedDegreeQuote.stamp j).
 destruct (FixedDegreeQuote.at_degree j d (PeanoNat.Nat.le_refl d)) as [size issue].
 eapply (Receiver.with_bank nil (numeral size) Bot);intros J f mv R tables installed small.
 rewrite ArithmeticCallSyntax.numeral_rename in installed.
 set (b:=Room.records (numeral size) R tables).
 pose (models:=and_left _ _ _ installed).
 assert(fit:widths J b (numeral size)).
 { intros [|[|[|[|[|[|[|i]]]]]]] mem;try (exfalso;cbn in mem;lia);
   first [exact (ArithmeticTermTowerBounds.height_monotone 0 1280 (PeanoNat.Nat.le_0_l _) J (numeral size))
         |exact (ArithmeticTermTowerBounds.height_monotone 0 1536 (PeanoNat.Nat.le_0_l _) J (numeral size))
         |exact (ArithmeticTermTowerBounds.height_monotone 0 1792 (PeanoNat.Nat.le_0_l _) J (numeral size))]. }
 pose(rows:=issue J b models fit).
 set (out:=RoundLogic.fields (RoundLogic.front 8 b ++ [SixCode.certificate j;SixCode.wire s;Quotation.labelled j]) (fun _=>Zero)).
 exact (FixedDegreeBottom.exclude d J out (and_intro _ _ _ models rows)).
Qed.

Theorem closed_clash t (proof:DirectRKernel.Core.Typed ε t DirectRCodes.Codes.Bottom) :
 Theories.Provable Theories.TEA (HWArithmetic.encode Bot).
Proof.
 destruct (FixedDegreeQuoteRanks.choose _ _ _ _ proof) as [s subject].
 destruct (FixedDegreeQuoteTyping.elaborate _ _ _ _ proof empty ltac:(constructor)
    (fun i=>match i with end) s HereditaryEvaluation.bottom 1 subject bottom_tag
    DirectRLogic.NegativeLogic.bottom_formation) as [j].
 exact (HWDeduction.closed_proof _ (reject_row j)).
Qed.
Print Assumptions reject_row.
Print Assumptions closed_clash.
