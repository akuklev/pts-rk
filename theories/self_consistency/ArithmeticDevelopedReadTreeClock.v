(** Keep the three bounded construction witnesses at the original typing
    predecessor and forget their size data at the already checked firing. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticFusedWindowTypeRead ArithmeticDevelopedReadTreeWitness
 ArithmeticDevelopedTypingReadClock ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation.
Module ArithmeticDevelopedReadTreeClock.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition reading:=ArithmeticDevelopedTypingReadClock.Reading (ArithmeticDevelopedReadTreeWitness.result true)
 (ArithmeticDevelopedReadTreeWitness.result_ren true)(ArithmeticDevelopedReadTreeWitness.result_sub true)(ArithmeticDevelopedReadTreeWitness.bound true).
Definition line:=ArithmeticDevelopedTypingReadClock.Witness.line reading.
Definition line_ren:=ArithmeticDevelopedTypingReadClock.Witness.line_ren reading.
Definition use:=ArithmeticDevelopedTypingReadClock.Witness.use reading.
Definition enter:=ArithmeticDevelopedTypingReadClock.Witness.enter reading.
Definition induction:=ArithmeticDevelopedTypingReadClock.Witness.induction reading.
Theorem compact G Q K N F v r cap j (bank:derives G(line Q K N F v r cap j)):
 derives G(ArithmeticDevelopedTypingReadClock.line Q K N F v r cap j).
Proof.
 apply ArithmeticDevelopedTypingReadClock.enter;intros J f n k E D u t A more input.
 pose proof(more _ bank)as prev;rewrite line_ren in prev.
 eapply ArithmeticDevelopedReadTreeWitness.compact;eapply use;[exact prev|exact input].
Qed.
End ArithmeticDevelopedReadTreeClock.
Print Assumptions ArithmeticDevelopedReadTreeClock.compact.
Print Assumptions ArithmeticDevelopedReadTreeClock.induction.
