(** An offset preserves the outer constructor and the physical mark.
    These two fields suffice to read a root grade in any final rank table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
  EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPairDeductions
  ArithmeticTreeCodes ArithmeticDiscreteOrder ArithmeticRelativeHornSyntax ArithmeticHornProofs ArithmeticCallBounds ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticCheckerProgram
  ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticBinaryConstructors ArithmeticNormalConstructors
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
  ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticWitnessAssignments
  ArithmeticOffsetShiftProgram ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampShiftFrame
  ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticRankedGradeFunctionality
  ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticFusedOccurrenceCopyOffsetEdge
  ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedQueryPath
  ArithmeticFusedOccurrenceCopyTree ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.

Module ArithmeticDevelopedOffsetHeadGrade.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticOffsetShiftProgram.ArithmeticOffsetShiftProgram
  ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
  ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation up := ArithmeticClauseFormula.up.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation key := ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds := ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation path := ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation has z t := (ArithmeticBoundedQuantifierBlocks.exists_block 1 t (Eq (up 1 t) (unary z (Var 0)))).

Local Lemma has_ren z t f : rename_formula f (has z t) = has z (rn f t).
Proof. rewrite ArithmeticBoundedClauseSyntax.block_rename. cbn [rename_formula].
  rewrite ArithmeticBoundedClauseSyntax.up_rename, ArithmeticArgumentPruning.unary_rename. reflexivity. Qed.
Local Lemma has_sub z t f : subst_formula f (has z t) = has z (subst_term f t).
Proof. rewrite ArithmeticGroundHornSyntax.block_subst. cbn [subst_formula].
  rewrite ArithmeticGroundHornSyntax.lifted_up, ArithmeticTypedVariable.unary_subst. reflexivity. Qed.
Local Lemma introduce G z t y (raw : derives G (Eq t (unary z y))) : derives G (has z t).
Proof.
  eapply (ArithmeticWitnessAssignments.witnesses G 1 t _ (fun _ => y)).
  - intros i h. eapply ArithmeticOrderDeductions.right_equality; [apply symmetry; exact raw|].
    apply ArithmeticCallBounds.forget_successor, ArithmeticPairDeductions.right_bound.
  - cbn [subst_formula]. rewrite ArithmeticLocalAssignments.assign_up, ArithmeticTypedVariable.unary_subst. exact raw.
Qed.
Local Lemma read_tag G z j t y (view : derives G (has z t)) (raw : derives G (Eq (unary j y) t)) :
  derives G (Eq (atom z) (atom j)).
Proof.
  eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1); [|exact view].
  unfold ArithmeticQuantifierBlocks.raise.
  match goal with |- derives (?H :: ?K) _ =>
    pose (mv := ArithmeticSourceModelWitnesses.under_block 1 G t H);
    pose proof (mv _ raw) as shifted;
    pose (hd := here K H)
  end.
  cbn [rename_formula] in shifted |- *. rewrite ArithmeticArgumentPruning.unary_rename in shifted. unfold atom; rewrite !ArithmeticCallSyntax.numeral_rename.
  eapply ArithmeticPairDeductions.first. eapply transitivity; [apply symmetry; exact hd|apply symmetry; exact shifted].
Qed.
Local Lemma shift_clause G z j t u x y (input : derives G (Eq (unary j x) t))
  (output : derives G (Eq (unary j y) u)) (old : derives G (has z t)) : derives G (has z u).
Proof.
  eapply (introduce _ _ _ y). eapply transitivity; [apply symmetry; exact output|].
  apply ArithmeticCallCongruence.pair_equal; [apply symmetry; exact (read_tag _ _ _ _ _ old input)|apply eq_reflexivity].
Qed.

Local Lemma shift_raw G z W R U k d t u
  (model : derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) U (Succ W)))
  (edge : derives G (ArithmeticOffsetShiftProgram.fact U (Succ W) k d t u)) :
  derives G (Imp (has z t) (has z u)).
Proof.
  pose (qs := [k;d;t;u]).
  eapply (ArithmeticRelativeHornCases.run ArithmeticOffsetShiftProgram.program G W R (Succ W) U (Succ W) (invoke Shift qs));
    [|eapply ArithmeticRelativeHornCases.member_instance; [exact model|exact (and_left _ _ _ edge)|exact (and_right _ _ _ edge)]].
  repeat split; try exact tt.
  all: match goal with |- ArithmeticRelativeHornCases.branch ?r _ _ _ _ _ _ _ _ =>
    unfold ArithmeticRelativeHornCases.branch, ArithmeticQuantifierBlocks.raise;
    match goal with |- derives (?H :: ?K) _ =>
      let args := (eval cbv [sort_rule below_rule above_rule node_rule ArithmeticRelativeHornSyntax.body
                       ArithmeticHornProofs.head ArithmeticOffsetShiftProgram.query] in
                         (ArithmeticHornProofs.head (ArithmeticRelativeHornSyntax.body r))) in
      lazymatch args with invoke Shift ?xs =>
        pose (input := ArithmeticRelativeHornArguments.argument _ r R (Succ W) U (Succ W) Shift xs qs 2 eq_refl (here K H));
        pose (output := ArithmeticRelativeHornArguments.argument _ r R (Succ W) U (Succ W) Shift xs qs 3 eq_refl (here K H))
      end
    end
  end.
  all: cbn [rename_formula]; rewrite !has_ren; apply imp_intro;
    eapply shift_clause; [apply under; exact input|apply under; exact output|apply here].
Qed.

Local Lemma shift_head G z p k d t u
  (edge : derives G (ArithmeticFusedOccurrenceCopyOffsetEdge.edge p k d t u))
  (old : derives G (has z t)) : derives G (has z u).
Proof.
  eapply (ArithmeticDevelopedNormalSupply.fresh G p). intros J f R Z Y U T mv store. rewrite has_ren.
  pose (raw := ArithmeticFusedOccurrenceCopyOffsetEdge.read J (ren f p) _ _ _ _ Y U
    (ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ store)
    (ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ store)
    (ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ store)
    (ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ store)
    ltac:(lift mv edge ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren)).
  eapply imp_elim; [eapply shift_raw; [exact (ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ store)|exact raw]|lift mv old has_ren].
Qed.
Local Definition motive z := ArithmeticRankedOccurrenceInduction.Motive
  (fun _ _ _ t _ _ _ => has z t)
  (fun _ _ _ _ _ _ _ => ltac:(apply ArithmeticBoundedQuantifierBlocks.exists_bounded, bounded_eq))
  (fun _ _ _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ t _ _ _ f => has_ren z t f) (fun _ _ _ t _ _ _ f => has_sub z t f).

Definition tag_of k := match k with
  | Leaf v => ArithmeticNormalConstructors.leaf_tag v
  | _ => tag (node k)
  end.
Local Definition payload k (s : nat -> term) := match k with
  | Leaf _ => s 2 | _ => pair_term (s 2) (s 3) end.
Local Lemma encoded k s : source k s = unary (tag_of k) (payload k s).
Proof. destruct k; reflexivity. Qed.

Theorem against G p n t l m u a Q d v h k s
  (fit : bounds G p n t l) (stop : bounds G p m u a)
  (route : derives G (path p (key n t l) (key m u a)))
  (raw : derives G (Eq (source k s) t)) (label : derives G (Eq (stamp k s) l))
  (model : derives G (model_at Q)) (row : derives G (entry Q d m u a v h)) :
  derives G (Eq (grade k s) v).
Proof.
  assert (hd : derives G (has (tag_of k) u)).
  { eapply (ArithmeticDevelopedOffsetInduction.along G (motive (tag_of k)) p Zero Zero n t l m u a fit stop route).
    - eapply introduce. apply symmetry. rewrite <- encoded. exact raw.
    - intros J f mv K j slots more ranges edge prior. eapply shift_head; [|exact prior].
      exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edge))). }
  pose (lab := transitivity _ _ _ _ label (symmetry _ _ _ (ArithmeticDevelopedOffsetInduction.same_label _ _ _ _ _ _ _ _ fit stop route))).
  eapply (ArithmeticRankedRedexCases.invert _ _ _ _ _ _ _ _ _ model row).
  intros J f mv j r costs ed en term_eq stamp_eq eg eh guards kids.
  pose proof (mv _ hd) as hd'. rewrite has_ren in hd'. rewrite encoded in term_eq.
  pose (tags := read_tag _ _ _ _ _ hd' term_eq).
  pose proof (mv _ lab) as lab'. cbn [rename_formula] in lab' |- *.
  rewrite ArithmeticRankStampShiftFrame.stamp_rename in lab'. rewrite ArithmeticRankStampShiftFrame.grade_rename.
  pose (stamps := transitivity _ _ _ _ lab' (symmetry _ _ _ stamp_eq)).
  eapply transitivity; [|exact eg].
  destruct k as [[]|[]|[]], j as [[]|[]|[]];
    first [exact stamps|exact (ArithmeticPairDeductions.first _ _ _ _ _ stamps)|
           exact (ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ stamps))|
           apply false_elim; eapply imp_elim; [|exact tags]; apply ArithmeticCallBounds.numeral_distinct; discriminate].
Qed.
End ArithmeticDevelopedOffsetHeadGrade.
Print Assumptions ArithmeticDevelopedOffsetHeadGrade.against.
