(** Pass the opened generation packet directly to the deletion ledger.
    The two physical output wires remain the caller's literal link fields. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedGeneration Require Domain Result.
From ManuscriptPricedDeletion Require Ledger.
From ManuscriptPricedLabels Require Budget Outputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition wires(p v:env)x y T i:=nth i[p 3;p 4;p 5;p 6;v 1;v 3;p 7;p 8;v 0;v 2;Result.written p v;p 11;p 12;x;y;T]Zero.
Definition operand_height(p:env):=Budget.height(Domain.height(Add(p 21)(p 22))).
Definition body_height(p:env):=Budget.height(p 21).
Local Ltac field r:=first[exact(and_left _ _ _ r)|let t:=constr:(and_right _ _ _ r)in field t].
Theorem inputs G W R p v x y T (src:Models.models G W R(p 0)(p 1)(p 0)(p 2))
 (known:derives G(Result.rows p v)):
 Ledger.inputs G(wires p v x y T)(operand_height p)(body_height p).
Proof.
 apply(Outputs.from_fields G W R(p 0)(p 1)(p 0)(p 2)(wires p v x y T)(Domain.height(Add(p 21)(p 22)))(p 21)src);
 field known.
Qed.
Print Assumptions inputs.
