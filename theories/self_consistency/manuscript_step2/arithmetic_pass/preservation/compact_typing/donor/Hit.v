(** Initialize the deletion donor for the term selected by the operand
    subpass of an actual firing application. *)
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions.
From ManuscriptPositiveRouting Require HitTyping RoundBudget.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptCompactPassInput Require Seed HitOperand.
From ManuscriptDeletionConversion Require OperandDonor.
From ManuscriptDeletionInitial Require Initial.
From ManuscriptCompactDonor Require Processed.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.

Theorem from_site G e a h v F L U N x y cf cu c V H W R D E q T g p P K
 (models : derives G (HitTyping.models e))
 (site : HitTyping.site G e a h v F L U N x y cf cu c)
 (funds : derives G (subst_formula e (RoundBudget.funding Var)))
 (raw : derives G (model W R (Succ W)))
 (six : derives G (TypingProgram.model V R (Succ W) H))
 (processed : derives G (typed V H (a 0) D E q U T g))
 (dst : derives G (model (OperandDonor.width p) P (Succ (OperandDonor.width p))))
 (recv : derives G (TypingProgram.model (OperandDonor.width p) P (Succ (OperandDonor.width p)) K))
 (depth : derives G (Le (a 0) (Succ (p 0))))
 (room : derives G (Le (Seed.base (e 20)) (Add (p 30) (a 0)))) :
 derives G (Initial.initialized p K (a 0) U).
Proof.
 pose proof (HitOperand.price G e a h v F L U N x y cf cu c models site
   V H W R D E q T g raw six processed funds) as cost.
 exact (Processed.from_typing G p V H W R P K (a 0) D E q U T g
   raw six processed dst recv depth (transitive _ _ _ _ cost room)).
Qed.
Print Assumptions from_site.
