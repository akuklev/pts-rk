(** Public deduction ascribed directly to the independent register-level sentences. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic.
From ManuscriptRetainedOperatorClosed Require Endpoint Literal.
Import ListNotations ElementaryArithmetic.ElementaryArithmetic.
Theorem weak:derives [] Literal.weak.
Proof. exact(Endpoint.universal false). Qed.
Theorem strong:derives [] Literal.strong.
Proof. exact(Endpoint.universal true). Qed.
Print Assumptions weak.
Print Assumptions strong.
