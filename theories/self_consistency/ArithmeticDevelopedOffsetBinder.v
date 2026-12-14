(** Offsetting a lambda offsets its annotation at the incoming cutoff
    and its body under one additional binder. The actual parent mark
    supplies both physical child observations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFiniteSetActions ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticFusedOccurrenceCopyOffsetParts ArithmeticOffsetShiftNodeView
 ArithmeticDevelopedObservedNode ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedOffsetBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation lam:=(binary TLam). Local Abbreviation tag:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation edge:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge. Local Abbreviation size:=ArithmeticFusedOccurrenceCopyOffsetEdge.size.
Local Abbreviation cap:=ArithmeticFusedOccurrenceCopyOffsetEdge.cap. Local Abbreviation now:=ArithmeticDevelopedObservedNode.now. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Ltac distinct E:=solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact E];discriminate].
Lemma head G p k d f x u (op:derives G(edge p k d(lam f x)u)):derives G(shape true u).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J z R Z Y U T ext bank;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(ext _ op)as moved;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren,ArithmeticBinaryConstructors.binary_rename in moved.
 pose(raw:=ArithmeticFusedOccurrenceCopyOffsetEdge.read J(rr z p)_ _ _ _ Y U(ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ bank)
 (ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ bank)(ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ bank)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ bank)moved).
 pose(parts:=ArithmeticOffsetShiftNodeView.node_view J ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ (rn z f)(rn z x)(rn z u)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ bank)raw).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact parts];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply ArithmeticFusedOccurrenceCopyHead.shape_at;eapply and_left;apply here.
Qed.
Lemma cap_ren p f:rn f(cap p)=cap(rr f p).
Proof. unfold cap,ArithmeticFiniteSetActions.capacity;cbn[rename_term];rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren;reflexivity. Qed.
Lemma child G (left:bool) p k d f x F X (op:derives G(edge p k d(lam f x)(lam F X))):
 derives G(edge p (if left then k else Succ k) d(if left then f else x)(if left then F else X)).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?H::?K) _=>pose(g:=fun i=>2+i);pose(ext:=ArithmeticSourceModelWitnesses.under_block 2 G(cap p)H);
 pose(bank:=here K H);pose(J:=H::K)end.
 pose proof(ext _ op)as shifted;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren,!ArithmeticBinaryConstructors.binary_rename in shifted.
 assert(fit:forall i,i<2->derives J (Le(Var i)(cap(rr g p))))by(intros i small;rewrite <-cap_ren;apply under,ArithmeticClauseAssignments.variable_bound;exact small).
 pose(raw:=ArithmeticFusedOccurrenceCopyOffsetEdge.read _ (rr g p)_ _ _ _ (Var 1)(Var 0)(fit 1 ltac:(lia))(fit 0 ltac:(lia))(and_left _ _ _ bank)(and_right _ _ _ bank)shifted).
 pose(parts:=ArithmeticFusedOccurrenceCopyOffsetParts.nodes _ ArithmeticBinaryConstructors.LamNode ArithmeticBinaryConstructors.LamNode _ _ _ _ _ _ _ _ _ (and_right _ _ _ bank)raw).
 destruct left;[exact(and_left _ _ _ parts)|exact(and_right _ _ _ parts)].
Qed.
Lemma observed_row G p d n f x k i l b g h (model:derives G(ArithmeticRankedRedexCases.model_at(pars p)))(row:derives G(ArithmeticRankedRedexCases.entry(pars p)d n(lam f x)(tag k i l b)g h)):
 derives G(And(now p n f l)(now p (Succ n) x b)).
Proof.
 eapply(ArithmeticRankedRedexCases.invert G(pars p)d n(lam f x)(tag k i l b)g h _ model row).
 intros J z ext v s fits ed en et el eg eh side data;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 destruct v as [[]|[]|[]];try solve[distinct et].
 cbn[rename_formula];rewrite !ArithmeticDevelopedObservedNode.now_ren.
 unfold tag in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 pose(first:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et);pose(second:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et).
 pose(marks:=ArithmeticPairDeductions.second _ _ _ _ _ el);pose(lm:=ArithmeticPairDeductions.first _ _ _ _ _ marks);pose(rm:=ArithmeticPairDeductions.second _ _ _ _ _ marks).
 pose(en1:=successor _ _ _ en). destruct data as [lhs rhs]. apply and_intro.
 - eapply(ArithmeticDevelopedObservedNode.at_entry J(rr z p)(s 0)(rn z n)(rn z f)(rn z l)(s 6)_);eapply ArithmeticFactTransport.transport;[|exact lhs];repeat first[split|exact tt|apply eq_reflexivity|assumption].
 - eapply(ArithmeticDevelopedObservedNode.at_entry J(rr z p)(s 0)(Succ(rn z n))(rn z x)(rn z b)(s 7)_);eapply ArithmeticFactTransport.transport;[|exact rhs];repeat first[split|exact tt|apply eq_reflexivity|assumption].
Qed.
Theorem observed G p n f x k i l b (models:derives G(ArithmeticUniformStampObservers.models p))(parent:derives G(now p n(lam f x)(tag k i l b))):
 derives G(And(now p n f l)(now p (Succ n) x b)).
Proof.
 eapply(ArithmeticDevelopedObservedNode.open_node G p n(lam f x)(tag k i l b)_ parent).
 intros J z d g h ext row;rewrite ArithmeticBinaryConstructors.binary_rename in row;unfold tag in row;rewrite !ArithmeticCallSyntax.pair_rename in row.
 cbn[rename_formula];rewrite !ArithmeticDevelopedObservedNode.now_ren.
 pose proof(ext _ models)as mp;rewrite ArithmeticUniformStampObservers.models_ren in mp.
 eapply observed_row;[exact(and_left _ _ _ (and_right _ _ _ mp))|exact row].
Qed.
End ArithmeticDevelopedOffsetBinder.
Print Assumptions ArithmeticDevelopedOffsetBinder.child.
Print Assumptions ArithmeticDevelopedOffsetBinder.observed.
