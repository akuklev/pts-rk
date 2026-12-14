(** Follow the original typing at a copied application in its small checker.
    The signed observer fixes the hidden product by typing functionality. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedCompactVariableOrigin ArithmeticNormalizedApplicationOrigin ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticTypingFunctionality
 ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences.
Module ArithmeticFusedCompactSpineChild.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation rn:=rename_term.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Theorem operator G Q M n D f x T S (mq:derives G(conditions Q))(mm:derives G(conditions M))(incl:derives G(inc Q M))
 (parent:derives G(typed Q n D(app f x)T))(known:derives G(ty M n D f S)):derives G(typed Q n D f S).
Proof.
 pose(children:=ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.AppNode n f x mq(and_right _ _ _ parent)).
 assert(nf0:derives G(nf Q n f))by exact(ArithmeticFusedZeroHead.first G Q ArithmeticBinaryConstructors.AppNode n f x mq(and_right _ _ _ parent)).
 eapply(ArithmeticNormalizedApplicationOrigin.observe G Q n D f x T _ mq(and_left _ _ _ parent)(and_right _ _ _ children)).
 intros J h A B ca i cb j t hc ha m fields;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose(Z:=rename_parameters h M). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions Z)).
 pose(copy:=ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename):derives J(inc(rename_parameters h Q)Z)).
 pose(small:=and_left _ _ _ fields).
 pose(large:=ArithmeticTypedSourceTransfer.auxiliary J (rename_parameters h Q)Z ArithmeticNormalizedProgram.Typing _ copy small).
 pose(e:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ cfg)(normal_model _ _ cfg)large ltac:(lift m known ArithmeticTypedEnvironmentSyntax.typing_rename)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact small];eqs|lift m nf0 ArithmeticHereditaryNormalSyntax.normal_rename].
Qed.
End ArithmeticFusedCompactSpineChild.
Print Assumptions ArithmeticFusedCompactSpineChild.operator.
