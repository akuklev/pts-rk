(** The observer allocated above the destination cannot satisfy the smallness
    premise of whole-model transfer back into that same destination. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticTermTowerBounds ArithmeticExponentLaws ArithmeticDiscreteOrder.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Theorem incompatible G K M v (allocated : derives G (ArithmeticTypedSourceTransfer.includes K M))
 (source_bound : derives G (ArithmeticFusedPathDeclarationSquarePrice.bounds M (iterate 1150 v)))
 (destination : derives G (ArithmeticFusedPathDeclarationSquarePrice.radius v K)) : derives G Bot.
Proof.
 pose (small := iterate 1150 v).
 pose (inc := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ allocated))).
 pose (reverse := transitive _ _ _ _ (and_left _ _ _ destination) (transitive _ _ _ _ inc (and_left _ _ _ source_bound))).
 apply (imp_elim _ _ _ (ArithmeticDiscreteOrder.successor_impossible G small)).
 eapply transitive;[exact (ArithmeticExponentLaws.lower G small)|].
 exact (transitive _ _ _ _ (height_monotone 1151 3413 ltac:(lia) G v) reverse).
Qed.
Print Assumptions incompatible.
