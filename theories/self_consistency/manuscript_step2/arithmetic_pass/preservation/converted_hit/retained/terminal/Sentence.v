(** Universal closure over the old width, tables and seven typing fields. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticCheckerFacts
 ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptRetainedDomain Require Domain.
From ManuscriptRetainedTerminal Require Packet Endpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition matrix (v:env) :=
 Imp (TypingProgram.model (v 0)(v 2)(Succ(v 3))(v 1))
 (Imp (GradeInduction.typed (v 0)(v 1)(v 4)(v 5)(v 6)(v 7)(v 8)(v 9)(v 10))
 (Imp (Not(Domain.good(v 7)(v 7))) (Packet.result(v 0)(v 1)(v 7)))).
Definition statement := ArithmeticQuantifierBlocks.alls 11 (matrix Var).
Lemma small v:bounded(matrix v).
Proof. apply bounded_imp;[apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|].
 apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;[apply bounded_imp;[apply Domain.small|constructor]|apply Packet.small]]. Qed.
Theorem universal:derives [] statement.
Proof. do 11 apply all_intro;do 3 apply imp_intro.
 eapply Endpoint.from_row;[apply under,under,here|apply under,here|apply here]. Qed.
Print Assumptions small.
Print Assumptions universal.
