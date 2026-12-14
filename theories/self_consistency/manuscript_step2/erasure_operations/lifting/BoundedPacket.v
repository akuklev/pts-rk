(** Boundedness of the entire allocated output, including the returned models. *)
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax
 ArithmeticLeastModelSubstitution ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureLifting Require Export Endpoint.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Ltac rows :=
 lazymatch goal with
 | |-bounded(And _ _)=>apply bounded_and;rows
 | |-bounded(BEx _ _)=>apply bounded_ex;rows
 | |-bounded(Le _ _)=>apply bounded_le
 | |-bounded(model _ _ _)=>apply ArithmeticHornModelSubstitution.original_model_bounded
 | |-bounded(ArithmeticOffsetShiftProgram.model _ _ _ _ _)=>apply ArithmeticOffsetShiftProgram.model_bounded
 | |-bounded(TypingProgram.model _ _ _ _)=>apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded
 | |-bounded(fact _ _ _ _)=>apply fact_bounded
 | |-bounded(erases _ _ _ _ _)=>apply fact_bounded
 | |-bounded(Storage.paid _ _)=>apply bounded_le
 | |-bounded(ArithmeticOffsetShiftProgram.fact _ _ _ _ _ _)=>apply ArithmeticOffsetShiftProgram.fact_bounded
 end.
Lemma basis_bounded e:bounded(basis e).
Proof. unfold basis,coherent,ArithmeticOffsetShiftCoherenceSetup.conditions,scoped,active;rows. Qed.
Lemma pair_bounded e d:bounded(Occurrence.pair e d).
Proof. unfold Occurrence.pair,written,out,active,off;rows. Qed.
Theorem result_bounded z n k t y d:bounded(result z n k t y d).
Proof. apply locals_bounded,bounded_and;[apply basis_bounded|apply pair_bounded]. Qed.
