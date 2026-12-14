(** Read the right endpoint of the completed left child at transitivity.
    Tag that exact proof with the original source tagger. *)
From ManuscriptSourceSix Require Export SignedOriginal.
From ManuscriptArithmeticDecoration Require Import Storage TagPackets TagInduction TagInductionRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition tagged e t A c x h:=And(fact(e 1)(Succ(e 0))Tree[c;tj(e 8)(e 9)t A])
 (ready_formula(e 0)(e 2)c x h).
Definition packet e t A:=ArithmeticBoundedQuantifierBlocks.exists_block 3(ceiling(e 0))
 (tagged(act(up 3)e)(up 3 t)(up 3 A)(Var 2)(Var 1)(Var 0)).
Lemma fields_sub e t A c x h s:subst_formula s(tagged e t A c x h)=
 tagged(act(st s)e)(st s t)(st s A)(st s c)(st s x)(st s h).
Proof. unfold tagged;cbn[subst_formula];rewrite fact_subst,formula_sub;unfold tj;cbn[map];
 rewrite ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma fields_ren e t A c x h f:rename_formula f(tagged e t A c x h)=
 tagged(act(rn f)e)(rn f t)(rn f A)(rn f c)(rn f x)(rn f h).
Proof. unfold tagged;cbn[rename_formula];rewrite fact_rename,formula_ren;cbn[map];rewrite ArithmeticTypedSourceTreeViews.tj_rename;reflexivity. Qed.
Lemma packet_ren e t A f:rename_formula f(packet e t A)=packet(act(rn f)e)(rn f t)(rn f A).
Proof. unfold packet;rewrite ArithmeticBoundedClauseSyntax.block_rename,fields_ren,!ArithmeticBoundedClauseSyntax.up_rename,ceiling_ren.
 unfold tagged,act;cbn beta;rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma small e t A:bounded(packet e t A).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;[apply fact_bounded|].
 unfold ready_formula;apply bounded_and;[apply fact_bounded|apply bounded_and;constructor]. Qed.
Lemma seal G e t A c x h (P:derives G(tagged e t A c x h)):derives G(packet e t A).
Proof. pose(reg:=SignedRows.regs[h;x;c]). pose(tag:=and_left _ _ _ (and_right _ _ _ P)).
 eapply(ArithmeticWitnessAssignments.witnesses G 3 _ _ reg).
 - intros [|[|[|i]]] hi;try lia;apply ArithmeticDiscreteOrder.reflects;
   first[exact(field_bound _ _ _ _ _ 2 tag)|exact(field_bound _ _ _ _ _ 1 tag)|exact(field_bound _ _ _ _ _ 0 tag)].
 - rewrite fields_sub,!ArithmeticLocalAssignments.assign_up;unfold tagged,act;cbn beta;rewrite !ArithmeticLocalAssignments.assign_up;exact P.
Qed.
Theorem from_completed G e cap c l t A
 (old:derives G(OriginalPackets.completed cap c(ej(e 8)(e 9)l t A)))
 (width:derives G(Le cap(e 0)))(R:derives G(original e))(tags:derives G(SubjectTags.model(ceiling(e 0))(e 2))):
 derives G(packet e t A).
Proof.
 pose(decoded:=PacketRows.read true G cap c(e 8)(e 9)l t A(e 0)(e 1)old width R).
 eapply PacketRows.with_rows;[exact decoded|]. intros J f mv g cf lc rc rows;rewrite packet_ren.
 pose(p:=and_left _ _ _ (and_right _ _ _ rows)).
 pose proof(mv _ R)as raw;unfold original in raw;rewrite model_rename in raw.
 pose proof(mv _ tags)as H;rewrite TagInductionRules.model_ren in H.
 pose(tag:=TagInduction.typing _ _ _ _ _ _ _ _ _ raw H p).
 eapply TagPackets.open_packet;[exact tag|]. intros K j mo x h ready;rewrite packet_ren.
 pose proof(mo _ p)as trow;rewrite fact_rename in trow;cbn[map]in trow;rewrite ArithmeticTypedSourceTreeViews.tj_rename in trow.
 eapply seal;apply and_intro;[exact trow|exact(LeafOccurrence.formula_of _ _ _ _ _ _ ready)].
Qed.
Print Assumptions small.
Print Assumptions from_completed.
