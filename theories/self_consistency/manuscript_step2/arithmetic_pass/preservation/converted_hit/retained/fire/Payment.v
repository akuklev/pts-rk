(** Pay the lifted operand, the selected child and the enclosing lambda at
    the original application's two child allowances. *)
From Stdlib Require Import Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedReturn Require Heights Payment.
From ManuscriptPricedFire Require Bills.
From ManuscriptPricedFireBody Require Account.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation scale := Heights.scale.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation Q := Double.ceiling.

Definition height d h := Storage.steps 17 (Double.score (Double.score (Succ d) h) h).

Theorem at_application G z q (positive : le G (Succ Zero) z)
 (priced : le G q (Q (height (Account.operand z) (Account.operator z)))) :
 le G q (Q (scale 48 z)).
Proof.
 pose (operand := Account.label G 27 z (scale 27 z) positive (reflexive _ _)).
 pose (family := Account.label G 0 z z positive (Heights.start G z)).
 pose (lift := Heights.steps G 1 34 z _ ltac:(pose proof (Nat.pow_nonzero 2 34 ltac:(lia));lia) positive operand).
 pose (times := Heights.times G 8 3 7 z _ ltac:(vm_compute;lia) family).
 assert (payload : le G (Double.score (Succ (Account.operand z)) (Account.operator z)) (scale 36 z)).
 { apply Heights.add; [exact lift|eapply Bills.widen; [|exact times];lia]. }
 assert (selected : le G (Double.score (Double.score (Succ (Account.operand z)) (Account.operator z))
                              (Account.operator z)) (scale 37 z)).
 { apply Heights.add; [exact payload|eapply Bills.widen; [|exact times];lia]. }
 eapply transitive; [exact priced|apply Double.mono].
 eapply Bills.widen; [|exact (ManuscriptPricedReturn.Payment.steps G 17 37 z _ ltac:(lia) ltac:(lia) positive selected)]; lia.
Qed.
Print Assumptions at_application.
