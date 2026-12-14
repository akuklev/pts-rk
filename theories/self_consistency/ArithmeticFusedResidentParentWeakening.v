(** Carry a recovered, sort-typed operand through the actual product
    declaration. The source and destination may have different tables.
    Only the input checker's bounds enter the existing weakening price. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds ArithmeticProjectedBinderWeakening ArithmeticOperationLeaves ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticFusedZeroBinderPrice ArithmeticSortEndpointTyping ArithmeticNumericConstructors ArithmeticFusedSpineSortResult
 ArithmeticFactTransport ArithmeticTypedSourceLeafPackets ArithmeticTypingContext ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourcePackets ArithmeticCallSyntax.
Module ArithmeticFusedResidentParentWeakening.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation raw P op xs:=(fact(syntax_table P)(Succ(syntax_bound P))op xs).
Local Abbreviation num P c i:=(raw P Natural[c;i]). Local Abbreviation sh P x H:=(raw P Shift[Zero;x;H]).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation ready:=ArithmeticProjectedBinderWeakening.available. Local Abbreviation fund K L:=(And(Le(iterate 256 L)(syntax_bound K))(Le(iterate 256 L)(normal_bound K))).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma zero_code G K X (cfg:derives G(conditions K))(bs:derives G(Le(iterate 256 X)(syntax_bound K))):derives G(num K(nc 0)Zero).
Proof.
 apply ArithmeticNumericConstructors.zero;[exact(original_model _ _ cfg)|].
 eapply transitive;[|exact bs].
 pose proof(expression_bound(invoke Natural[Zero;Zero])G (fun _=>Zero)X(fun _=>zero G X))as p.
 rewrite ArithmeticCallSyntax.invoke_subst in p;eapply transitive;[exact p|apply height_monotone;vm_compute;lia].
Qed.
Theorem in_context G K M V X n D y c ci L a ai H
 (space:derives G(ready K M(syntax_bound K)V))(pay:derives G(fund K X))
 (nn:derives G(Le n X))(dd:derives G(Le D X))(cc:derives G(Le c X))
 (nt:derives G(typed K n D y(srt c)))(number:derives G(num K c ci))
 (decl:derives G(typed K n D L(srt a)))(label:derives G(num K a ai))(edge:derives G(sh K y H)):
 derives G(typed M(Succ n)(xt D L)H(srt c)).
Proof.
 pose(cfg:=and_left _ _ _ space).
 pose(valid:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ cfg)(and_left _ _ _ nt)).
 pose(room:=ArithmeticSortEndpointTyping.funding G K K X n D c cfg cfg(and_left _ _ _ pay)(and_right _ _ _ pay)nn dd cc).
 pose(level:=ArithmeticFusedSpineSortResult.at_index G K K n D c ci room valid number).
 pose(input:=and_intro _ _ _ nt(and_intro _ _ _ level(and_intro _ _ _ (zero_code G K X cfg(and_left _ _ _ pay))(and_intro _ _ _ decl label)))).
 eapply(ArithmeticProjectedBinderWeakening.observe G K M(syntax_bound K)(syntax_table K)V n D y(srt c)L H(nc 0)Zero a ai _ space(original_model _ _ cfg)input edge).
 intros J f Z m pack;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose proof(and_left _ _ _ pack)as shifted;rewrite ArithmeticArgumentPruning.unary_rename in shifted.
 pose(out:=and_left _ _ _ (and_right _ _ _ pack)).
 pose(mq:=and_left _ _ _ (and_right _ _ _ space)).
 pose(same:=ArithmeticOperationLeaves.shift_sort_value _ _ _ _ _ _ _ (original_model J(rename_parameters f M)ltac:(lift m mq conditions_rename))shifted).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ out)];eqs|exact(and_right _ _ _ out)].
Qed.
End ArithmeticFusedResidentParentWeakening.
Print Assumptions ArithmeticFusedResidentParentWeakening.in_context.
