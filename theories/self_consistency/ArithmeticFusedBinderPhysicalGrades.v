(** A lambda at any digit of the copied function's physical history forces
    the original domain grade strictly below the retained declaration grade.
    The endpoint need not have finished normalizing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticFusedBinderOperatorOrigin
 ArithmeticFusedBinderInertHistory ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypingRowDescent ArithmeticTypedEnvironmentSyntax ArithmeticApplicationHistoryGuard
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticBoundedDigits
 ArithmeticLambdaWorkerProfile ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticFusedBinderPhysicalGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation place:=ArithmeticFusedOperandScene.scene. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation app:=(binary TApp).
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Abbreviation paid:=ArithmeticFusedBinderOperatorOrigin.paid. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Theorem at_digit G Q K N F T R budget v r n k C D u j f a X U V c av d bv tr hc ha fr p end0 len H i y (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(scene:derives G(place Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (normal:derives G(nf N(Succ n)(app f a)))(source:derives G(mix Q N j(Succ n)C f a X U V c av d bv tr hc ha))
 (sub:derives G(raw M k u f fr))(pm:derives G(frame p))(history:derives G(hist(p 0)(p 5)n fr end0 len H))
 (index:derives G(Le i len))(actual:derives G(digit H(Succ(p 0))i y))(fires:derives G(lam y)):derives G(paid M n C X av bv(r 8)).
Proof.
 pose(B:=Add fr(radius p)).
 pose(choice:=ArithmeticFusedBinderOperatorOrigin.at_copy G Q K N F T R budget v r n k C D u j f a X U V c av d bv tr hc ha fr B
 rs scene fit normal source sub(ArithmeticAdditionCancellation.extend_right _ _ _)).
 pose(first:=ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ history). pose(last:=ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ history).
 pose(run:=ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ history).
 pose(suffix:=ArithmeticLambdaWorkerProfile.trim G(p 0)(p 5)n H i y end0(transitive _ _ _ _ index(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ history))
 last actual(ArithmeticNormalHistoryTraversal.shorten _ _ _ _ _ _ _ index run)).
 pose(lam_end:=ArithmeticApplicationHistoryGuard.prefix G p n y end0 i pm suffix fires).
 eapply or_elim;[exact choice|apply here|apply false_elim].
 eapply imp_elim;[eapply ArithmeticFusedOccurrenceCopySpineClosed.no_lambda|apply under;exact lam_end].
 eapply(ArithmeticFusedBinderInertHistory.suffix _ p n fr end0 len H B len fr);
 [apply under;exact pm|apply ArithmeticDigitBounds.extend_left|apply under;exact history|apply reflexive|apply under;exact first|apply here].
Qed.
End ArithmeticFusedBinderPhysicalGrades.
Print Assumptions ArithmeticFusedBinderPhysicalGrades.at_digit.
