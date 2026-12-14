(** Substitution on the eleven actual signed/contextual constructors,
    including the annotated physical beta contraction. *)
From ManuscriptPassSignedWalk Require Import Frame.
From ManuscriptPassSignedWalk Require Contract Induction.
Import ElementaryArithmetic.ElementaryArithmetic.

Theorem walk G e signed key n k d u s t x y (fixed:derives G (services e))
 (row:derives G (input e signed n key s t)) (l:derives G (live e n k d u)) (cuts:derives G (substitutions e k u s t x y)):
 derives G (answer e signed n key x y).
Proof. exact (Induction.with_beta Contract.beta G e signed key n k d u s t x y fixed row l cuts). Qed.
Print Assumptions walk.
