(** The actual word used by the forward construction can live in a large
    step table. Its term digits have the much smaller raw-term bound at
    every position, including the first and last. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFixedForwardSyntax ArithmeticFixedForwardModels ArithmeticFixedForwardBudget
 ArithmeticFixedForwardInvariant ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodes ArithmeticNormalHistoryCodes ArithmeticNormalHistoryCodeSyntax
 ArithmeticNormalNodeEnvelope ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticAffineIterationEnvelope ArithmeticWeakTargetNodesSyntax
 ArithmeticTermNodesProgram ArithmeticSubstitutionCodeSetup ArithmeticScopeModelRecovery ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticPairEnvelope ArithmeticPrefixRules ArithmeticBoundedDigits ArithmeticParallelPassBudget ArithmeticBoundedDigitSubstitution
 ArithmeticOrderDifference ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSuffixDigitBound.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation rn:=rename_term. Local Abbreviation dig:=ArithmeticBoundedDigits.digitF.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation raw:=ArithmeticFixedForwardBudget.raw. Local Abbreviation step:=ArithmeticFixedForwardBudget.step. Local Abbreviation nodes:=ArithmeticFixedForwardBudget.nodes.
Local Abbreviation context:=ArithmeticFixedForwardBudget.context. Local Abbreviation exponent:=ArithmeticFixedForwardBudget.exponent.
Local Abbreviation entry:=ArithmeticFixedForwardSyntax.entry. Local Abbreviation cfg:=ArithmeticFixedForwardSyntax.conditions.
Local Abbreviation quad:=ArithmeticQuadraticEnvelope.value. Local Abbreviation cm:=ArithmeticUniformNormalCodeStep.models.
Local Abbreviation nm:=ArithmeticNormalNodeEnvelope.models. Local Abbreviation sc:=ArithmeticSubstitutionCodeSetup.scope_head.
Local Abbreviation capacity:=ArithmeticScopeModelRecovery.capacity.

Lemma scope_mono G K a b (ab:derives G(Le a b)):derives G(Le(sc K a)(sc K b)).
Proof.
 pose(v:=fun t i=>match i with 0=>K|_=>t end).
 pose proof(ArithmeticParallelPassBudget.expression_monotone(sc(Var 0)(Var 1))G(v a)(v b) ltac:(intros [|i];[apply reflexive|exact ab]))as h.
 rewrite !ArithmeticSubstitutionCodeSetup.scope_head_subst in h;exact h.
Qed.
Lemma cap_mono G a b(ab:derives G(Le a b)):derives G(Le(capacity a)(capacity b)).
Proof.
 pose proof(ArithmeticParallelPassBudget.expression_monotone(capacity(Var 0))G(fun _=>a)(fun _=>b) ltac:(intros;exact ab))as h.
 rewrite !ArithmeticScopeModelRecovery.capacity_subst in h;exact h.
Qed.
Lemma code_limit G B R N T V Q C H K S a b (ab:derives G(Le a b))(m:derives G(cm B R N T V Q C H K S b)):
 derives G(cm B R N T V Q C H K S a).
Proof.
 pose(raw0:=and_left _ _ _ m). pose(sm:=scope_mono G K a b ab).
 unfold cm;apply and_intro;[unfold ArithmeticSubstitutionCodeSetup.models;repeat first[solve[field raw0]|solve[eapply transitive;[exact sm|field raw0]]|apply and_intro]|].
 apply and_intro;[field m|apply and_intro;[field m|eapply transitive;[exact(cap_mono _ _ _ sm)|field m]]].
Qed.
Lemma node_limit G B R N T V Q C H a b (ab:derives G(Le a b))(m:derives G(nm B R N T V Q C H b)):
 derives G(nm B R N T V Q C H a).
Proof.
 unfold nm;repeat first[solve[field m]|apply and_intro].
 eapply transitive;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ m))))].
 do 2 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|]).
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact ab|apply reflexive].
Qed.

Theorem at_elapsed G f t z l L i e y (V:=step(f 0)(f 1)(f 2))
 (conf:derives G(cfg f))(start:derives G(entry f Zero t))(len:derives G(Le l(f 1)))
 (walk:derives G(hist V(f 11)(f 13)t z l L))(position:derives G(Eq(Add i e)l))(digit:derives G(dig L(Succ V)i y)):
 derives G(Le y(raw(f 0)(f 1))).
Proof.
 pose(charts:=and_left _ _ _ conf).
 pose(cm0:=ArithmeticFixedForwardModels.code_models _ _ _ _ _ _ _ _ _ _ _ _ _ _ charts).
 pose(nm0:=ArithmeticFixedForwardModels.node_models _ _ _ _ _ _ _ _ _ _ _ _ _ _ charts).
 pose(n:=f 13). pose(b:=f 0). pose(age:=f 1). pose(K:=context b age). pose(S0:=nodes b age). pose(seed:=ArithmeticFixedForwardBudget.seed b).
 pose(qb:=ArithmeticQuadraticEnvelope.monotone G b b l age(reflexive G b)len).
 pose(cb:=ArithmeticAffineIterationEnvelope.monotone G (ArithmeticUniformNormalCodeStep.rate K S0)seed l age len).
 pose(nm1:=node_limit _ _ _ _ _ _ _ _ _ _ _ qb nm0).
 pose(cm1:=code_limit _ _ _ _ _ _ _ _ _ _ _ _ _ cb cm0).
 pose(ln:=ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ walk).
 pose(rr:=ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ walk).
 pose(first:=ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ walk).
 pose(counts:=ArithmeticNormalHistoryNodes.all_times _ _ _ _ _ _ _ _ _ b n L l t nm1 ln rr first(and_left _ _ _ start)).
 pose(nb:=ArithmeticAdditionOrder.monotone G n b S0 S0 (ArithmeticFixedForwardInvariant.context_bound _ _ conf)(reflexive G S0)).
 pose(term0:=ArithmeticNormalHistoryCodes.bounded _ _ _ _ _ _ _ _ _ K S0 b seed n L l t e i y cm1 ln rr nb counts qb first(and_right _ _ _ start)position digit).
 apply(ArithmeticFixedForwardBudget.code_raw G b age e y);[|exact(and_right _ _ _ term0)].
 eapply transitive;[|exact len];eapply right_equality;[exact position|apply ArithmeticDigitBounds.extend_left].
Qed.
End ArithmeticFusedSuffixDigitBound.
Print Assumptions ArithmeticFusedSuffixDigitBound.at_elapsed.
