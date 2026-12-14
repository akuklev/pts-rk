(** The original operand of a changing registered application is itself
    a lambda. A positive-grade neutral would remain variable-headed
    after the source offset, substitution, and every physical pass. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison
 ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticHereditaryNormalSetup ArithmeticFusedSelectedIndexedPosition
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPathStart ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup
 ArithmeticFusedOccurrenceCopySpineNeutralSource ArithmeticFusedOccurrenceCopySpineSource ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineSubstitution
 ArithmeticFusedOccurrenceCopySpineOffset ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticOccurrenceCopyDescent
 ArithmeticDevelopedPositiveOperand ArithmeticDevelopedFiringBudget ArithmeticDevelopedFiringApplication ArithmeticDevelopedInertPath ArithmeticDevelopedSourceChecks
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedFiringOrigin ArithmeticDevelopedPathInvariant ArithmeticUniformStampObservers ArithmeticLiftedPassStorage ArithmeticLiftedPassRows.
Module ArithmeticDevelopedFiringOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField.
Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point. Local Abbreviation code:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation limit:=ArithmeticFusedOccurrenceCopySpineDemand.carrier. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation offset:=ArithmeticOffsetSubstitutionSetup.offset_bound. Local Abbreviation ck:=ArithmeticHereditaryNormalSetup.conditions. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Theorem at_origin G X Z P w Q U D V T oh th p q s n t l u a i j
 (allow:derives G(facts X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(code n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (b:bounds G p n t l)(app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u)):
 derives G(shape true(w 5)).
Proof.
 pose(head:=ArithmeticDevelopedFiringApplication.source G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(prices:=ArithmeticDevelopedFiringBudget.at_origin G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))). pose(pos:=and_right _ _ _ (and_left _ _ _ data)).
 pose(state:=and_right _ _ _ (and_left _ _ _ pos)). pose(cf:=and_right _ _ _ (and_right _ _ _ pos)).
 pose(raw:=and_left _ _ _ cf). pose(shifted:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 pose(lim:=and_left _ _ _ (and_right _ _ _ hit)).
 assert(initial:bounds G p(s 4)(s 8)(s 9))by(repeat split;field lim).
 pose(B:=Add(offset P)(Add(w 8)(limit p))).
 pose(os:=ArithmeticAdditionCancellation.extend_right G(offset P)(Add(w 8)(limit p))).
 pose(cs:=ArithmeticDigitBounds.extend_left G(offset P)(Add(w 8)(limit p))).
 pose(ps:=transitive G _ _ B(ArithmeticDigitBounds.extend_left G(w 8)(limit p))cs).
 pose(ws:=transitive G _ _ B(ArithmeticAdditionCancellation.extend_right G(w 8)(limit p))cs).
 pose(off:=fun z=>transitive G _ _ B(ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G _ _ Shift [Zero;s 2;w 5;s 5]z shifted))os).
 pose(cb:=fun z=>transitive G _ _ B(ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G _ _ Substitute[s 3;s 5;s 6;s 8]z raw))ws).
 assert(tab:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field allow).
 assert(orig:derives G(signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(field allow).
 assert(check:derives G(ck(obs X)))by(field allow).
 assert(table:derives G(chart X Z))by(field allow).
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by(field allow).
 pose(src:=and_left _ _ _ (and_right _ _ _ data)).
 pose proof(all_elim G _ (s 6)(ArithmeticFusedOccurrenceCopySpineSource.rows_checked G X Z(s 0)(s 1)B check table))as line.
 rewrite ArithmeticFusedOccurrenceCopySpineSource.prop_inst in line.
 pose(old:=ArithmeticFusedOccurrenceCopySpineNeutralSource.from_declaration G X(s 0)(s 1)B(s 6)(cb 2)
 (ArithmeticFusedOccurrenceCopySpineSource.use G X Z(s 0)(s 1)B(s 6)_ _ line(cb 2)head src)).
 pose(out:=ArithmeticDevelopedPositiveOperand.heads G X Z(w 3)D(w 5)V(w 6)(w 7)oh i B check table(and_right _ _ _ orig)(and_left _ _ _ tab)
 (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ orig))))(and_left _ _ _ (and_right _ _ _ prices))(off 2)).
 eapply or_elim;[exact out|apply here|apply false_elim].
 match goal with |-derives (?H::?J) _=>pose(K:=H::J);pose(move:=fun A(v:derives G A)=>under J H A v)end.
 pose(co:=ArithmeticOffsetSubstitutionSetup.coherence_conditions G P(and_left _ _ _ fund)).
 pose(lifted:=ArithmeticFusedOccurrenceCopySpineOffset.move K B _ _ _ Zero(s 2)(w 5)(s 5)(move _ (ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ co))(zero _ _)(move _ (off 1))(move _ (off 3))(move _ shifted)(here _ _)).
 pose(cp:=ArithmeticFusedOccurrenceCopySpineSubstitution.move K B(w 8)(w 9)(s 3)(s 5)(s 6)(s 8)(move _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tab))))
 (imp_intro _ _ _ (under _ _ _ lifted))(move _ (cb 3))(move _ raw)(move _ old)).
 pose(excl:=ArithmeticDevelopedInertPath.excludes G p q B(s 4)(s 8)(s 9)n t l u a r ps initial b(and_right _ _ _ (and_right _ _ _ hit))op lam).
 exact(imp_elim _ _ _ (move _ excl)cp).
Qed.
End ArithmeticDevelopedFiringOperand.
Print Assumptions ArithmeticDevelopedFiringOperand.at_origin.
