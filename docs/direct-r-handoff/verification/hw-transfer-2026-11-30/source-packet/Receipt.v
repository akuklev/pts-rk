(** Each saved physical certificate can be handed back through the starting
    receipt's stored-row / ordinary-witness interface. *)
From SubstitutionBinders Require Import Ops.
From SignedPacket Require Packet SourceRule.
From LocalLookup Require CallerEdge StoredRows.
From TreePilot Require Complete Storage.
From CutLocal Require CutProjection.
From SourcePackets Require SourceTree.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn := rename_term.

Lemma lookup_tree G R Q xs i c j (listed : nth_error xs i = Some (c,j)) (trees : derives G (Packet.rows R Q xs)) :
  derives G (fact R (Succ Q) Tree [c;j]).
Proof.
  revert xs listed trees. induction i as [|i ih]; intros [|[p k] tail] listed trees;
    cbn in listed; try discriminate.
  - inversion listed; subst. exact (and_left _ _ _ trees).
  - exact (ih tail listed (and_right _ _ _ trees)).
Qed.

Theorem receipt_field G V xs i c j (listed : nth_error xs i = Some (c,j)) (packet : derives G (Packet.saved V xs)) :
  derives G (And (CallerEdge.stored V j) (Complete.witness V j)).
Proof.
  enough (row : derives G (CallerEdge.stored V j))
    by exact (and_intro _ _ _ row (SourceTree.write_tree _ _ _ row)).
  eapply ex_elim; [exact packet|]. unfold shift_formula. rewrite StoredRows.stored_ren.
  match goal with |- derives (?H::?K) _ =>
    pose (r := and_right _ _ _ (here K H));
    pose (m := and_left _ _ _ r);
    pose (trees := and_right _ _ _ r) end.
  assert (member : nth_error (Packet.move S xs) i = Some (rn S c,rn S j)).
  { unfold Packet.move. now rewrite nth_error_map, listed. }
  pose (tr := lookup_tree _ _ _ _ _ _ _ member trees).
  apply CallerEdge.allocate; intros J f R M mv target proj.
  pose proof (mv _ m) as sm. rewrite model_rename in sm.
  pose proof (mv _ tr) as tree. rewrite fact_rename in tree.
  eapply CutProjection.project; [exact target|exact proj|].
  exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (reflexive _ _) sm target tree).
Qed.

Corollary regenerated_price G Q :
  derives G (Le (Storage.table_bound (Conversion.price Q)) (iterate 81 Q)).
Proof.
  change 81 with (Storage.table_cost+28). rewrite iterate_add.
  apply Storage.cost_table, SourceRule.checker_price.
Qed.
Check SourceRule.source_rule.
Check SourceRule.proper_children.
Check SourceRule.deduction.
Check SourceRule.inference_bounded.
Print Assumptions receipt_field.
Print Assumptions regenerated_price.
