(** Keep the three bounded construction witnesses at the original typing
    predecessor and forget their size data at the already checked firing. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticDevelopedTypingClockOffset
 ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticFusedWindowTypeRead ArithmeticDevelopedReadTreeWitness
 ArithmeticDevelopedTypingReadClock ArithmeticDevelopedReadTreeClock ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation.
Module ArithmeticDevelopedReadTreeSourceClock.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Theorem original_cap G Q K N F v r j
 (bank:derives G(ArithmeticDevelopedReadTreeClock.line Q K N F v r(ArithmeticDevelopedTypingClockOffset.cap Q)j)):
 derives G(ArithmeticDevelopedTypingReadClock.line Q K N F v r(normal_bound Q)j).
Proof.
 apply ArithmeticDevelopedTypingReadClock.enter;intros J f n k E D u t A more input.
 pose proof(more _ bank)as prev;rewrite ArithmeticDevelopedReadTreeClock.line_ren,ArithmeticDevelopedTypingClockOffset.cap_ren in prev.
 eapply ArithmeticDevelopedReadTreeWitness.compact;eapply ArithmeticDevelopedReadTreeClock.use;[exact prev|].
 apply and_intro;[exact(and_left _ _ _ input)|].
 pose(rest:=and_right _ _ _ input).
 apply and_intro;[|exact(and_right _ _ _ rest)].
 eapply ArithmeticOrderDeductions.transitive;[exact(and_left _ _ _ rest)|apply ArithmeticTermTowerBounds.increasing].
Qed.
End ArithmeticDevelopedReadTreeSourceClock.
Print Assumptions ArithmeticDevelopedReadTreeSourceClock.original_cap.
