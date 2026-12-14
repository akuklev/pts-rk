(** A conversion after deleting any telescope slot.  Identify both chosen
    erasures of the substituted classifiers in the fixed walk machine.
    Only the transformed signed certificate is exported. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.
From ManuscriptPassSignedWalk Require Import Frame.
From ManuscriptPassSignedWalk Require Selection Walk Composition.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require RawWrites.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation raw W R:=(model W R (Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R (Succ W) H).

Theorem equation G e V H C T n k d u a A B A' B' s t x y key
 (fixed:derives G (services e)) (live:derives G (Frame.live e n k d u))
 (eqn:derives G (input e true n key s t))
 (base:derives G (raw C T)) (old:derives G (six V H C T))
 (operand:derives G (erases V H n a u))
 (left:derives G (erases V H (Succ n) A s)) (right:derives G (erases V H (Succ n) B t))
 (lc:derives G (RawWrites.sub C T k a A A')) (rc:derives G (RawWrites.sub C T k a B B'))
 (lx:derives G (erases (e 7) (e 8) n A' x)) (ry:derives G (erases (e 7) (e 8) n B' y)):
 derives G (answer e true n key x y).
Proof.
 pose (sc:=Frame.original_scopes G e true n key s t fixed eqn).
 pose (dst:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ fixed))).
 pose (six':=Composition.receiver G e fixed).
 apply (Walk.walk G e true key n k d u s t x y fixed eqn live),and_intro.
 - exact (Selection.row G e V H C T (e 7) (e 8) (e 5) (e 6) n k d u s x a A A'
     fixed live (and_left _ _ _ sc) base old dst six' operand left lc lx).
 - exact (Selection.row G e V H C T (e 7) (e 8) (e 5) (e 6) n k d u t y a B B'
     fixed live (and_right _ _ _ sc) base old dst six' operand right rc ry).
Qed.
Print Assumptions equation.
