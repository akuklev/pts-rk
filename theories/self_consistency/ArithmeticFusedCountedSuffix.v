(** Bound the Standard count for a prefix followed by a contextual walk.
    The existential count is charged to the walk carrier and length, even
    when checking that count requires larger original and Standard tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticModelCarrier
 ArithmeticRelativeModelCarrier ArithmeticSuccessorDeductions ArithmeticGreedyStandardReadback ArithmeticGreedySeparateReadback ArithmeticGreedyStandardAdvance
 ArithmeticGreedyStandardCount ArithmeticGreedyStandardHistorySyntax ArithmeticSeededStandardHistory ArithmeticSeededGreedyReadback ArithmeticReadbackCommonChain ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticAdditionOrder ArithmeticSeededStandardReadback ArithmeticTermTowerBounds ArithmeticReplacementCodeBudget
 ArithmeticRawExponentBudget ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticAffineIterationEnvelope ArithmeticConstructedStandardReadbackSyntax
 ArithmeticConstructedStandardReadback ArithmeticOriginalStepProgram ArithmeticNormalHistorySyntax ArithmeticStandardBoundedPrefix ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedCountedSuffix.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.ProjectField.
Local Abbreviation common:=ArithmeticStandardChainSyntax.common.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation bound:=ArithmeticGreedySeparateReadback.budget.
Local Abbreviation cap:=ArithmeticGreedyStandardCount.count.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation sf:=ArithmeticStandardProgram.fact.
Local Abbreviation orig:=ArithmeticOriginalStepProgram.model.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation norm:=ArithmeticNormalizedFacts.fact.
Local Abbreviation normal_model:=ArithmeticNormalizedFacts.model.
Local Ltac carry m H law := ea_transport m H law.
Local Ltac part:=first [apply reflexive|apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[|apply ArithmeticDigitBounds.extend_left];part].
Lemma tables G W V I J N NI HI VI R Q A0 F0 H0 S0 T C n s j y u l L B A F H S X
 (Width:derives G (Le (bound W V I J N n s (Add j l)) B)) (MR:derives G (model W R (Succ W))) (MQ:derives G (orig V R (Succ W) Q))
 (PI:derives G (chain I NI HI VI A0 F0 H0 S0)) (SI:derives G (fact A0 (Succ I) Scope [n;s])) (Seed:derives G (sf VI S0 n s j y))
 (MJ:derives G (model J T (Succ J))) (MN:derives G (normal_model N T (Succ J) C (Succ N))) (T0:derives G (hist V Q n y u l L))
 (NF:derives G (norm C (Succ N) ArithmeticNormalizedProgram.Normal [n;u])) (M:derives G (common B A F H S)) (OX:derives G (orig B A (Succ B) X)):
 derives G (ArithmeticReadbackCommonChain.result B A F S n s (cap V (Add j l)) u).
Proof.
 pose (p:=ArithmeticGreedyStandardReadback.slots W V N R Q C Zero n s u (Add j l) L B A F H S X).
 assert (width:derives G (Le (ArithmeticGreedyStandardReadback.carrier W V N n s (Add j l)) B)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact Width]).
 assert (i:derives G (Le I B)) by (eapply transitive;[|exact Width];unfold bound;part).
 assert (j0:derives G (Le J B)) by (eapply transitive;[|exact Width];unfold bound;part).
 assert (n0:derives G (Le N B)) by (eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier;part).
 pose proof (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ M) as mo.
 pose proof (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ PI) as mi.
 pose proof (ArithmeticModelCarrier.original_fact G I B A0 A Scope [n;s] i mi mo SI) as sc.
 assert (Budget:ArithmeticSeededStandardHistory.resources G p).
 {constructor;[constructor;[exact M|exact sc|unfold p,ArithmeticGreedyStandardReadback.slots,ArithmeticGreedyStandardReadback.data;part|
 unfold p,ArithmeticGreedyStandardReadback.slots,ArithmeticGreedyStandardReadback.data;part|eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier,p,ArithmeticGreedyStandardReadback.slots;part]|
 exact MR|exact MQ|exact OX|eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier;part|
 eapply transitive;[|exact width];unfold ArithmeticGreedyStandardReadback.carrier;part|unfold p,ArithmeticGreedyStandardReadback.slots,ArithmeticGreedyStandardReadback.data;part]. }
 assert (done:derives G (ArithmeticGreedyStandardHistorySyntax.goal p)).
 {eapply (ArithmeticSeededStandardHistory.append G p y l j);[exact Budget|exact T0|apply reflexive|].
  eapply (ArithmeticGreedyStandardAdvance.recover G p n s y (cap V j) j I NI HI VI A0 F0 H0 S0);[exact (ArithmeticSeededStandardHistory.core _ _ Budget)|exact PI|exact SI|exact Seed|apply ArithmeticSeededStandardReadback.clock|].
  eapply transitive;[apply ArithmeticAffineIterationEnvelope.monotone,ArithmeticAdditionCancellation.extend_right|exact (ArithmeticSeededStandardHistory.count_room _ _ Budget)]. }
 apply and_intro;[exact sc|apply and_intro;[exact(and_left _ _ _ done)|apply and_intro;[|exact(and_right _ _ _ done)]]].
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ N B J B T A C F);[exact n0|exact j0|exact MJ|exact mo|exact MN|exact (ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ M)|exact NF].
Qed.

Local Abbreviation rn:=rename_term.
Local Abbreviation prefix:=ArithmeticSeededGreedyReadback.start.
Local Abbreviation co:=ArithmeticReadbackCommonChain.result.
Local Abbreviation walk:=ArithmeticNormalHistorySyntax.result.
Local Abbreviation up:=ArithmeticClauseFormula.up.

Lemma count_ren V i f:rn f(cap V i)=cap(rn f V)(rn f i).
Proof. unfold cap;rewrite ArithmeticAffineIterationEnvelope.value_rename;reflexivity. Qed.

Lemma enlarge G B R N S n s u a b (le:derives G(Le a b))(rd:derives G(co B R N S n s a u)):
 derives G(co B R N S n s b u).
Proof. apply and_intro;[field rd|apply and_intro;[field rd|apply and_intro;[field rd|]]].
 eapply ArithmeticStandardBoundedPrefix.enlarge;[exact le|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))]. Qed.

Theorem from_walk G W V p J N R Q T C n s j y u i B A F H S X
 (Width:derives G(Le(bound W V(p 0)J N n s(Add j i))B))
 (mr:derives G(model W R(Succ W)))(mq:derives G(orig V R(Succ W)Q))(st:derives G(prefix p n s j y))
 (mj:derives G(model J T(Succ J)))(mn:derives G(normal_model N T(Succ J)C(Succ N)))
 (w:derives G(walk V Q n y u i))(nf:derives G(norm C(Succ N)ArithmeticNormalizedProgram.Normal[n;u]))
 (m:derives G(common B A F H S))(ox:derives G(orig B A(Succ B)X)):
 derives G(co B A F S n s(cap V(Add j i))u).
Proof.
 unfold walk in w;eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 _);[|exact w];unfold ArithmeticQuantifierBlocks.raise.
 rewrite ArithmeticReadbackCommonChain.result_rename.
 match goal with |-derives (?D::?K) _=>pose(move:=ArithmeticSourceModelWitnesses.under_block 2 G (ArithmeticNormalHistorySyntax.storage V) D);pose(pt:=here K D)end.
 pose(k:=fun a=>2+a). pose(q:=ren k p). pose proof(move _ st)as sp;rewrite ArithmeticSeededGreedyReadback.start_ren in sp.
 pose(short:=ArithmeticAdditionOrder.monotone _ (up 2 j)(up 2 j)(Var 1)(up 2 i)(reflexive _ _)(and_left _ _ _ pt)).
 rewrite count_ren.
 eapply enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;exact short|].
 eapply(tables _ (up 2 W)(up 2 V)(q 0)(up 2 J)(up 2 N)(q 1)(q 2)(q 3)(up 2 R)(up 2 Q)(q 4)(q 5)(q 6)(q 7)
  (up 2 T)(up 2 C)(up 2 n)(up 2 s)(up 2 j)(up 2 y)(up 2 u)(Var 1)(Var 0)(up 2 B)(up 2 A)(up 2 F)(up 2 H)(up 2 S)(up 2 X)).
 - eapply transitive;[apply ArithmeticGreedySeparateReadback.monotone;exact short|].
   pose proof(move _ Width)as width;cbn[rename_formula]in width;rewrite ArithmeticGreedySeparateReadback.budget_rename in width;exact width.
 - carry move mr model_rename. - carry move mq ArithmeticOriginalStepProgram.model_rename.
 - field sp. - field sp. - field sp. - carry move mj model_rename. - carry move mn ArithmeticNormalizedFacts.model_rename.
 - exact(and_right _ _ _ pt). - carry move nf ArithmeticNormalizedFacts.fact_rename.
 - carry move m ArithmeticStandardChainSyntax.common_rename. - carry move ox ArithmeticOriginalStepProgram.model_rename.
Qed.
End ArithmeticFusedCountedSuffix.
Print Assumptions ArithmeticFusedCountedSuffix.from_walk.
