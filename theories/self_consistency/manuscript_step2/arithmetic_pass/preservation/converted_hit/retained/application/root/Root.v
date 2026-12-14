(** Physical beta for a principal body of applications, abstractions and leaves. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptRetainedRoot Require Cuts.
From ManuscriptApplicationDomain Require Domain.
From ManuscriptApplicationWalk Require Walk.
From ManuscriptApplicationRoot Require Start Dispatch.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition use:=Dispatch.use.

Theorem from_link G W R V H L K CW CR PW PH degree annotation a M d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(link:derives G(Cuts.hit PW PH degree annotation a))
 (good:derives G(Domain.good M(a 5)))(paid:Ledger.inputs G a d h)(go:use G a d h Z):derives G Z.
Proof.
 exact(Dispatch.from_link Walk.run G W R V H L K CW CR PW PH degree annotation a M d h Z
  source body operand raw pass link good paid go).
Qed.
Print Assumptions from_link.
