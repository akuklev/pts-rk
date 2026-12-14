(** Install the genuine caller's two formation grades at the selected
    operator after its actual binder offset, in any later observer
    registering that marked operator. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticRankStampNodes ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankedOffsetSupply ArithmeticRankedOccurrenceInduction
 ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedContext ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedOffsetReading ArithmeticFusedPathDeclarationVariableLaw
 ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedTerminalGrades ArithmeticFusedSelectedQuerySource ArithmeticDigitBounds
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedTerminalOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation mark:=ArithmeticRankedRedexCases.entry. Local Abbreviation md:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation lang:=ArithmeticFusedOccurrenceCopyInterface.language. Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation big:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation raw:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Abbreviation size:=ArithmeticRankStampWitness.carrier. Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation table:=ArithmeticFusedSelectedOffsetReading.table. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Lemma register G p q n m t l i j d g h (P:derives G(md p))(Q:derives G(md q))(known:derives G(reading p n t l i j))(row:derives G(mark q d m t l g h)):
 derives G(reading q m t l i j).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch lang G true p t l n i j);[exact known|].
 intros K z s mv _ side;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 eapply(ArithmeticFusedSelectedOffsetReading.register_row K(rr z p)(rr z q)(rn z n)(rn z m)(rn z t)(rn z l)(rn z i)(rn z j)(rn z d)(rn z g)(rn z h)(s 0)(s 1));
 [exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv P)|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv Q)|
 lift mv known ArithmeticFusedOccurrenceCopyInterface.reading_ren|unfold mark in row|-*;lift mv row ArithmeticRankedRedexProgram.fact_rename|eapply and_left;exact side].
Qed.
Theorem at_operand G X P w q N E b c n y f x T o uf fl d m g h
 (ck:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(ranked:derives G(md(src X)))(mq:derives G(md q))
 (machine:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))(paid:derives G(ArithmeticFusedPathDeclarationVariableLaw.law X w))(budget:derives G(fund X P w))
 (loc:derives G(anchor X P w N E b c n y))(orig:derives G(original X N E f x T o))(pick:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(box w)c f))
 (lambda:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(w 5)))(t0:derives G(Eq uf y))(l0:derives G(Eq fl(w 6)))(row:derives G(mark q d m uf fl g h)):
 derives G(reading q m uf fl(o 3)(o 5)).
Proof.
 pose(read0:=ArithmeticDevelopedTerminalGrades.terminal G X P w N E b c n y f x T o ck machine paid loc orig pick lambda).
 pose(state:=and_right _ _ _ loc).
 assert(amt:derives G(Le b(base P))).
 { eapply transitive;[|exact(and_left _ _ _ (and_right _ _ _ budget))].
   eapply transitive;[|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ orig))))].
   eapply right_equality;[apply symmetry;exact(and_left _ _ _ state)|apply ArithmeticDigitBounds.extend_left]. }
 eapply(ArithmeticRankedOffsetSupply.observer G P(size(obs X)));intros K z Z mv fresh;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(Y:=rx z X). pose(P1:=rp z P).
 pose proof(mv _ budget)as paid0;rewrite ArithmeticFusedSelectedPathStart.funded_ren in paid0.
 pose proof(mv _ state)as st;rewrite ArithmeticFusedSelectedContext.state_ren in st.
 pose(old:=ArithmeticFusedSelectedOffsetReading.offset K P1(src Y)Z(rn z(w 3))(rn z(w 5))(rn z(w 6))(rn z(o 3))(rn z(o 5))Zero(rn z b)(rn z y)
 (and_left _ _ _ paid0)(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv ranked)fresh(mv _ amt)(zero _ _)(and_right _ _ _ (and_right _ _ _ paid0))
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))ltac:(lift mv read0 ArithmeticFusedOccurrenceCopyInterface.reading_ren)).
 pose(v:=table(size(obs Y))(big P1)(raw P1)Z).
 pose(at_op:=ArithmeticFusedOccurrenceCopyInterfaceUse.point K v(Add(rn z(w 3))(rn z b))(rn z y)(rn z(w 6))(rn z uf)(rn z fl)(rn z(o 3))(rn z(o 5))(mv _ t0)(mv _ l0)old).
 eapply(register K v(rr z q)_ _ _ _ _ _ (rn z d)(rn z g)(rn z h)fresh(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv mq)at_op).
 unfold mark in row|-*;lift mv row ArithmeticRankedRedexProgram.fact_rename.
Qed.
End ArithmeticDevelopedTerminalOffset.
Print Assumptions ArithmeticDevelopedTerminalOffset.at_operand.
