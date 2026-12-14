(** Follow a retained variable through registered offsets. Its de Bruijn
    index may change. The eventual sweep returns that exact variable. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticOffsetVariableShape ArithmeticOffsetShiftProgram ArithmeticShiftVariableShape ArithmeticRankedOccurrenceInduction
 ArithmeticOccurrenceVariableAction ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors
 ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply
 ArithmeticDevelopedQueryPath ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetFrame ArithmeticDevelopedVariableOperand
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedVariablePath.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation var:=(unary TVar). Local Abbreviation atom:=ArithmeticFusedOccurrenceCopySpineTerminal.atom.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation off:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge.
Local Abbreviation pre:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables.
Lemma open_var G B t Z (input:derives G(ArithmeticShiftVariableShape.result B t))
 (go:forall K f c,mv G K f->derives K(Eq(rn f t)(var c))->derives K(rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact input];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.
Lemma offset G p k d t u (input:derives G(atom t))(edge:derives G(off p k d t u)):derives G(atom u).
Proof.
 eapply(open_var G t t _ input);intros J f c ext eq;rewrite ArithmeticFusedOccurrenceCopySpineTerminal.atom_ren.
 pose proof(ext _ edge)as ed;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in ed.
 pose(named:=ArithmeticDevelopedOffsetFrame.rename_edge J(ren f p)(rn f k)(rn f d)(rn f t)(rn f u)(var c)(rn f u)eq(eq_reflexivity _ _)ed).
 eapply(ArithmeticDevelopedNormalSupply.fresh J(ren f p));intros K g R Z Y U T more b;rewrite ArithmeticFusedOccurrenceCopySpineTerminal.atom_ren.
 pose proof(more _ named)as op;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren,ArithmeticArgumentPruning.unary_rename in op.
 pose(P:=ren g(ren f p)).
 pose(raw:=ArithmeticFusedOccurrenceCopyOffsetEdge.read K P _ _ _ _ Y U(ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ b)
 (ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ b)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)op).
 pose(leaf:=ArithmeticOffsetVariableShape.variable_view K _ Y U _ _ _ _(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b)raw).
 eapply(open_var _ _ _ _ leaf);intros H h j moved current;rewrite ArithmeticFusedOccurrenceCopySpineTerminal.atom_ren.
 exact(ArithmeticFusedOccurrenceCopySpineTerminal.variable _ _ _ current).
Qed.
Lemma atom_sub t f:subst_formula f(atom t)=atom(subst_term f t).
Proof. unfold atom;rewrite ArithmeticGroundHornSyntax.block_subst;cbn[subst_formula];rewrite ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition variable_motive:=ArithmeticRankedOccurrenceInduction.Motive(fun _ _ _ t _ _ _=>atom t)
 (fun _ _ _ t _ _ _=>ArithmeticShiftVariableShape.result_bounded t t)(fun _ _ _ _ _ _ _ _ _=>eq_refl)
 (fun _ _ _ t _ _ _ f=>ArithmeticFusedOccurrenceCopySpineTerminal.atom_ren t f)(fun _ _ _ t _ _ _ f=>atom_sub t f).
Theorem along G p n t l m u a (src:bounds G p n t l)(dst:bounds G p m u a)(route:derives G(pre p(key n t l)(key m u a)))(start:derives G(atom t)):
 derives G(And(atom u)(Eq a l)).
Proof.
 apply and_intro;[|exact(ArithmeticDevelopedOffsetInduction.same_label G p n t l m u a src dst route)].
 eapply(ArithmeticDevelopedOffsetInduction.along G variable_motive p Zero Zero n t l m u a src dst route start).
 intros J f ext K h s more fit shifted old;eapply offset;[exact old|eapply and_left;do 2 eapply and_right;exact shifted].
Qed.
Theorem sweep G q n t l u a (machine:derives G(tables q))(start:derives G(atom t))(edge:derives G(seen q n t l u a)):
 derives G(And(Eq u t)(Eq a l)).
Proof.
 eapply(open_var G t t _ start);intros K f c ext named;cbn[rename_formula].
 pose proof(ext _ machine)as ready;unfold tables in ready;rewrite ArithmeticLiftedPassProgram.model_ren in ready.
 pose proof(ext _ edge)as op;unfold seen in op;rewrite ArithmeticLiftedPassProgram.fact_ren in op.
 assert(current:derives K(seen(ren f q)(rn f n)(var c)(rn f l)(rn f u)(rn f a))).
 { eapply ArithmeticFactTransport.transport;[|exact op];repeat first[split|exact named|apply eq_reflexivity|exact tt]. }
 pose(result:=ArithmeticOccurrenceVariableAction.sweep K(ren f q)(rn f n)c(rn f l)(rn f u)(rn f a)ready current).
 apply and_intro;[eapply transitivity;[exact(and_left _ _ _ result)|apply symmetry;exact named]|exact(and_right _ _ _ result)].
Qed.
End ArithmeticDevelopedVariablePath.
Print Assumptions ArithmeticDevelopedVariablePath.along.
Print Assumptions ArithmeticDevelopedVariablePath.sweep.
