(** Read the destination tables, the shared proof key, and the bound
    independently of the recursive selector's public formula. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPricedOneConversion Require Lambda.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedChain Require Spine Reached Walk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation sh := (rename_term S).

Definition output (p x w:env) d h :=
 BEx (Exp (Exp (Add d (Mul (numeral 64) h))))
   (And (fact (sh (p 15)) (Succ (sh (p 14))) Rule
            [sh (w 1); sh (w 3); sh (w 4); Var 0; sh (w 11); sh (w 13); sh (x 6)])
        (fact (sh (p 17)) (Succ (sh (p 16))) Tree [Var 0; sh (w 12)])).

Theorem all_layers layers kind G p x w s d h (site : Reached.site G p x w)
 (price : Step.prices G p x w d h)
 (old : derives G (Eq (x 0) (Spine.code layers kind s))) :
 derives G (output p x w d h).
Proof. exact (Walk.build layers kind G p x w s d h site price old). Qed.

Theorem two_headers kind G p x w (s:env) d h (site : Reached.site G p x w)
 (price : Step.prices G p x w d h)
 (old : derives G (Eq (x 0)
   (Lambda.key (s 0) (s 1) (s 2) (s 3) (s 4)
     (Lambda.key (s 5) (s 6) (s 7) (s 8) (s 9) (unary (Leaves.tag kind) (s 10)))))) :
 derives G (output p x w d h).
Proof. exact (all_layers 2 kind G p x w s d h site price old). Qed.
Print Assumptions all_layers.
Print Assumptions two_headers.
