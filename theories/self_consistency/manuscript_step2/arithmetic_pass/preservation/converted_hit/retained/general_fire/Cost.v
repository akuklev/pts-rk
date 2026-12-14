(** The three raw outputs start at height d+8h. All retained lambdas share
    a single additional allowance of 64h. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedReturn Require Heights.
From ManuscriptPricedFire Require Bills.
From ManuscriptPricedFireBody Require Account.
From ManuscriptRetainedBudget Require Budget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation scale := Heights.scale.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation Q := Double.ceiling.

Theorem height G z (pos:le G (Succ Zero) z) :
 le G (Budget.height (Double.score (Account.operand z) (Account.operator z)) (Account.operator z))
      (scale 36 z).
Proof.
 pose (d:=Account.label G 27 z (scale 27 z) pos (reflexive _ _)).
 pose (h:=Account.label G 0 z z pos (Heights.start G z)).
 assert (eight:le G (Double.score (Account.operand z) (Account.operator z)) (scale 35 z)).
 { apply Heights.add; [exact d|]. eapply Bills.widen; [|exact (Heights.times G 8 3 7 z _ ltac:(vm_compute;lia) h)];lia. }
 apply Heights.add; [exact eight|].
 eapply Bills.widen; [|exact (Heights.times G 64 6 7 z _ ltac:(vm_compute;lia) h)];lia.
Qed.
Lemma selected G z q (positive:le G (Succ Zero) z)
 (priced:le G q (Q (Budget.height (Double.score (Account.operand z) (Account.operator z)) (Account.operator z)))) :
 le G q (Q (scale 48 z)).
Proof. eapply transitive; [exact priced|apply Double.mono].
 eapply Bills.widen; [|apply height,positive];lia. Qed.
Print Assumptions height.
