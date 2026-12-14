(** On the prescribed board, the same accepted residual has witnesses on
    opposite sides of its original application ticket. *)
From Stdlib Require Import List PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPaddedHit Require Site Padding Alternatives.
From ManuscriptHitPrice Require TraceAllowance.
From ManuscriptPaddedPrice Require Canonical.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Opaque Padding.val Canonical.threshold.
Definition threshold:=Nat.max Canonical.threshold(Padding.val Site.clean).
Definition sentence B:=Alternatives.result B(TraceAllowance.middle(numeral B)).
Theorem checked B (fits:threshold<=B):derives [] (sentence B).
Proof.
 apply Alternatives.at_board.
 - exact(Nat.le_trans _ threshold _ (Nat.le_max_r _ _) fits).
 - apply Canonical.fits;exact(Nat.le_trans _ threshold _ (Nat.le_max_l _ _) fits).
Qed.
Theorem example:derives [] (sentence threshold).
Proof. apply checked,Nat.le_refl. Qed.
Print Assumptions checked.
Print Assumptions example.
