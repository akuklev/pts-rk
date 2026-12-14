(** A bounded implication for use inside source-tree induction. The caller
    can recover a physical proof number in any larger original checker. *)
From SubstitutionBinders Require Import Ops.
From BinderConstruction Require SourceTree PhysicalCut.
From OriginalCutAllocation Require Price AtRoot.
From TreePilot Require Complete Steps Storage Price.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticFiniteSetActions
 ArithmeticHornModelSubstitution ArithmeticDomainDeductions ArithmeticPairEnvelope ArithmeticFormulaActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation cut_width := OriginalCutAllocation.Price.destination.
Local Abbreviation sh := shift_term.
Local Abbreviation rn := rename_term.

Definition output_width Q := Complete.carrier (cut_width (Complete.carrier (cut_width Q))).
Definition claim q (v:nat->term) := CutConversion.Children.label q (v 2)(binary GExtend (v 4)(v 6))(v 13)(v 14)(v 15).
Definition actual W S j := BEx W (fact (sh S) (Succ (sh W)) Tree [Var 0;sh j]).
Lemma actual_ren W S j f : rename_formula f(actual W S j)=actual(rn f W)(rn f S)(rn f j).
Proof. unfold actual,BEx;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term lift_rename];
 rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma enter G W S c j (h:derives G (fact S (Succ W) Tree [c;j])) : derives G (actual W S j).
Proof. apply (ex_intro _ _ c);unfold inst;cbn [subst_formula];rewrite fact_subst;
 cbn [map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Tree _ 0 h))|exact h].
Qed.

Theorem use_output G Q q v W S (proof:derives G (SourceTree.result q v Q))
 (consumer:derives G (model W S (Succ W))) (fits:derives G (Le (output_width Q) W)):
 derives G (actual W S (claim q v)).
Proof.
 eapply ex_elim;[exact proof|]. unfold shift_formula;rewrite actual_ren.
 match goal with |-derives (?H::?C) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G H);
   pose (pair:=and_right _ _ _ (here C H)) end.
 pose (sm:=and_left _ _ _ pair).
 eapply (PhysicalCut.open_code _ _ _ _ _ _ _ (and_right _ _ _ pair)).
 intros K f c mw input;rewrite actual_ren.
 pose proof (mw _ sm) as sm';rewrite model_rename in sm'.
 pose proof (mw _ (mv _ consumer)) as cm;rewrite !model_rename in cm.
 apply (enter _ _ _ c);exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mw _ (mv _ fits)) sm' cm input).
Qed.

Lemma destination_price G Q : derives G (Le (cut_width Q) (iterate 250 Q)).
Proof. unfold cut_width,OriginalCutAllocation.Price.budget;change 250 with (135+115);rewrite iterate_add;apply reflexive. Qed.
Theorem table_price G Q : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ(output_width Q))) (iterate 601 Q)).
Proof.
 change (derives G (Le (Storage.table_bound(cut_width(Complete.carrier(cut_width Q)))) (iterate 601 Q))).
 change 601 with (Storage.table_cost+(250+(TreePilot.Price.cost+250))).
 rewrite !iterate_add;apply Storage.cost_table.
 eapply transitive;[apply destination_price|apply monotone,TreePilot.Price.fits,destination_price].
Qed.
Definition inference q Q R v := Imp (And (model Q R (Succ Q)) (SourceTree.evidence q v R Q))
  (And (Le (ArithmeticFiniteSetActions.capacity (Succ (output_width Q))) (iterate 601 Q))
       (SourceTree.result q v Q)).
Theorem deduction q Q R v : derives [] (inference q Q R v).
Proof. apply imp_intro;apply and_intro;[apply table_price|].
 eapply SourceTree.construct;[eapply and_left|eapply and_right];apply here. Qed.
Theorem bounded_inference q Q R v : bounded (inference q Q R v).
Proof.
 unfold inference,SourceTree.evidence,SourceTree.result,AtRoot.returned,Complete.witness,
   Steps.has,SourceTree.rows,PhysicalCut.guards;cbn [SourceTree.syntax_rows PhysicalCut.sites map fst snd formulas].
 repeat first [apply ArithmeticHornModelSubstitution.original_model_bounded|apply fact_bounded|
   apply bounded_imp|apply bounded_ex|apply bounded_and|apply bounded_le|apply bounded_eq].
Qed.

(** Variables 0..21 are the input syntax and the three physical codes.
    Variables 22 and 23 are the original carrier and checker table. *)
Definition sentence q := Nat.iter 24 All (inference q (Var 22)(Var 23) Var).
Theorem closed q : derives [] (sentence q).
Proof. unfold sentence;cbn [Nat.iter];do 24 apply all_intro;apply deduction. Qed.
Print Assumptions use_output.
Print Assumptions table_price.
Print Assumptions bounded_inference.
Print Assumptions closed.

From SignedPacket Require Packet.
Section Children.
Variables (q:bool) (v:nat->term).
Let right_label := tj (v 1)(v 4)(v 6)(unary TSort(v 7)).
Let signed_label := ej (v 1)(v 4)(v 5)(v 6)(unary TSort(v 9)).
Let body_label := CutConversion.Children.label q (v 2)(binary GExtend (v 4)(v 5))(v 13)(v 14)(v 15).
(** Read three physical codes even when their child packets were booked at
    different heights. The destination is the caller's own original table. *)
Theorem read_children G Q R Vr Ve Vp W S
 (m:derives G(model Q R (Succ Q)))
 (syntax:derives G(SourceTree.rows v R Q))
 (cancel:derives G(PhysicalCut.guards R Q (SourceTree.cut_slots v)))
 (hr:derives G(Le Vr Q))(he:derives G(Le Ve Q))(hp:derives G(Le Vp Q))
 (r:derives G(Packet.saved Vr [(v 19,right_label)]))
 (e:derives G(Packet.saved Ve [(v 20,signed_label)]))
 (p:derives G(Packet.saved Vp [(v 21,body_label)]))
 (consumer:derives G(model W S (Succ W)))(fits:derives G(Le(output_width Q)W)):
 derives G (actual W S (claim q v)).
Proof.
 eapply (use_output _ Q q v W S);[|exact consumer|exact fits].
 eapply (SourceTree.construct _ _ _ q v m).
 unfold SourceTree.evidence;cbn [formulas].
 apply and_intro;[exact syntax|apply and_intro;[exact cancel|]].
 pose(rr:=Packet.read_packet _ _ _ _ _ hr m r).
 pose(er:=Packet.read_packet _ _ _ _ _ he m e).
 pose(pr:=Packet.read_packet _ _ _ _ _ hp m p).
 apply and_intro;[exact(and_left _ _ _ rr)|apply and_intro;[exact(and_left _ _ _ er)|]].
 apply and_intro;[exact(and_left _ _ _ pr)|apply eq_reflexivity].
Qed.
End Children.
Print Assumptions read_children.
