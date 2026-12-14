(** A variable that the physical substitution selects at zero has the
    same index in the original typing rule. Its captured lower row then
    types the returned value in that checker's own table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedSelectedVariable EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticDomainDeductions
 ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticModelCarrier ArithmeticNaturalFunctionality ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticTypingInversion ArithmeticNormalizedProgram ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticTreeDeductions
 ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticSelectedVariableClassifier ArithmeticCapturedVariableTyping ArithmeticCapturedLowerEntry
 ArithmeticFusedOccurrenceCopyChoice ArithmeticOccurrenceRouteAlternatives ArithmeticCapturedLiteralEntry ArithmeticDevelopedSelectedOperandIdentity ArithmeticSourceModelWitnesses
 ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticOccurrenceCopyCarrier ArithmeticStampCopySupply ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyHead ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourcePackets.
Module ArithmeticDevelopedSelectedReturnTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation var:=(unary TVar). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Definition cross := ArithmeticDevelopedSelectedVariable.cross.
Definition typed_index := ArithmeticDevelopedSelectedVariable.typed_index.

Theorem selected G q K s t x h y script
 (mr:derives G(model(q 0)(q 1)(Succ(q 0))))(mk:derives G(conditions K))
 (choice:derives G(picked q Zero t))(entry:derives G(lower K s t x h y script)):
 derives G(ty K(s 0)(s 1)(s 5)(s 6)).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true q Zero t Zero Zero Zero);[exact choice|].
 intros J f v more bounds data;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose(row0:=ltac:(lift more entry ArithmeticCapturedLowerEntry.row_ren):derives J(lower(rename_parameters f K)(rr f s)(rn f t)(rn f x)(rn f h)(rn f y)(rn f script))).
 pose(cfg:=ltac:(lift more mk conditions_rename):derives J(conditions(rename_parameters f K))).
 pose(eq0:=and_left _ _ _ data);pose(actual:=ArithmeticCapturedVariableTyping.variable _ _ _ _ _ _ _ _ _ row0 eq0).
 pose(numeric:=typed_index J(rename_parameters f K)(rn f(q 0))(rn f(q 1))(Succ(rn f(s 0)))(binary GExtend(rn f(s 1))(rn f(s 3)))(v 0)(rn f(s 4))Zero cfg
  ltac:(lift more mr model_rename)(and_right _ _ _ data)actual).
 exact(ArithmeticCapturedVariableTyping.zero _ _ _ _ _ _ _ _ _ cfg row0 eq0 numeric).
Qed.
Theorem identity G q K s t x h y script
 (mr:derives G(model(q 0)(q 1)(Succ(q 0))))(mk:derives G(conditions K))
 (choice:derives G(picked q Zero t))(entry:derives G(lower K s t x h y script)):
 derives G(And(Eq(s 5)(s 2))(Eq(s 6)(s 3))).
Proof. exact(ArithmeticDevelopedSelectedOperandIdentity.selected G q K s t x h y script mr mk choice entry(selected G q K s t x h y script mr mk choice entry)). Qed.
Theorem at_firing G p s r d old F Copy label flag B u K n D z A C returned V ca i cb j x h y script
 (mk:derives G(conditions K))(fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy label flag))
 (body:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true(r 3))))(out:derives G(Eq(r 9)(binary TLam B u)))
 (entry:derives G(lower K(ArithmeticCapturedLiteralEntry.slots n D z A C returned V ca i cb j)(r 3)x h y script)):
 derives G(And(Eq(r 9)(r 6))(And(Eq label(r 7))(And(Eq returned z)(Eq V A)))).
Proof.
 pose(q:=ArithmeticOccurrenceCopyCarrier.fields(r 0)(r 1)(ArithmeticStampCopySupply.copy_cap(ArithmeticUniformSweepBetaSource.worker p s r d))Copy).
 pose(mr:=ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ fr).
 assert(machine:derives G(ArithmeticOccurrenceCopyDescent.models q))by(apply and_intro;[exact mr|exact(and_left _ _ _ cp)]).
 assert(move:derives G(ArithmeticOccurrenceCopyDescent.move q Zero(r 6)(r 7)(r 3)(r 11)(r 9)label))by(apply and_intro;[exact(ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ fr)|exact(and_left _ _ _ (and_right _ _ _ cp))]).
 eapply or_elim;[exact(ArithmeticFusedOccurrenceCopyChoice.at_binary G true q Zero(r 6)(r 7)(r 3)(r 11)(r 9)label B u machine move out)| |].
 - apply false_elim;eapply imp_elim;[apply under;exact body|apply here].
 - match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(side:=here K H)end.
   pose(eq0:=and_right _ _ _ (and_right _ _ _ side)).
   apply and_intro;[exact(and_left _ _ _ eq0)|apply and_intro;[exact(and_right _ _ _ eq0)|]].
   exact(identity J q K(ArithmeticCapturedLiteralEntry.slots n D z A C returned V ca i cb j)(r 3)x h y script(under _ _ _ mr)(under _ _ _ mk)(and_left _ _ _ side)(under _ _ _ entry)).
Qed.
End ArithmeticDevelopedSelectedReturnTyping.
Print Assumptions ArithmeticDevelopedSelectedReturnTyping.selected.
Print Assumptions ArithmeticDevelopedSelectedReturnTyping.identity.
Print Assumptions ArithmeticDevelopedSelectedReturnTyping.at_firing.
