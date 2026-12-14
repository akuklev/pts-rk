(** A real cutoff or depth field pays the requested number of crossed binders.
    The same allocation works for all original sites within the body width. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDigitBounds ArithmeticTermTowerBounds.
From ManuscriptObservationCost Require Payment.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptErasureLifting Require Export Endpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Lemma cutoff_count G W R k d u b v(row:derives G(fact R(Succ W)Substitute[Add k d;u;b;v])):
 derives G(Le d W).
Proof. exact(transitive _ _ _ _(ArithmeticDigitBounds.extend_left _ k d)(Payment.within _ _ _ _ _ 0 row)). Qed.
Lemma depth_count G V H n d b v(row:derives G(erases V H(Add n d)b v)):derives G(Le d V).
Proof. exact(transitive _ _ _ _(ArithmeticDigitBounds.extend_left _ n d)(Payment.within _ _ _ _ _ 0 row)). Qed.
Theorem from_cutoff G V H W R z n k t y d X P j u b v
 (vc:derives G(Le V z))(wc:derives G(Le W z))(xc:derives G(Le X z))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (kn:derives G(Le k n))(operand:derives G(erases V H n t y))
 (site:derives G(fact P(Succ X)Substitute[Add j d;u;b;v])):
 derives G(Endpoint.result z n k t y d).
Proof. exact(Endpoint.at_budget _ _ _ _ _ _ _ _ _ _ _ vc wc raw six kn operand
 (transitive _ _ _ _(cutoff_count _ _ _ _ _ _ _ _ site)(transitive _ _ _ _ xc(ArithmeticTermTowerBounds.increasing 256 _ _)))). Qed.
Theorem from_depth G V H W R z n k t y d X J b v
 (vc:derives G(Le V z))(wc:derives G(Le W z))(xc:derives G(Le X z))
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (kn:derives G(Le k n))(operand:derives G(erases V H n t y))
 (site:derives G(erases X J(Add n d)b v)):
 derives G(Endpoint.result z n k t y d).
Proof. exact(Endpoint.at_budget _ _ _ _ _ _ _ _ _ _ _ vc wc raw six kn operand
 (transitive _ _ _ _(depth_count _ _ _ _ _ _ _ site)(transitive _ _ _ _ xc(ArithmeticTermTowerBounds.increasing 256 _ _)))). Qed.
Print Assumptions from_cutoff.
Print Assumptions from_depth.
