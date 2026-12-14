(** Rebuild a returning sort operand from its source application's proof.
    No typing or signed receipt for the returned operand is an input. *)
From SubstitutionBinders Require Import Ops.
From LocalLookup Require CallerEdge StoredRows AppGuards PassCast.
From CutLocal Require CutProjection.
From CutTransform Require SubstRules.
From RetainedCut Require Seed Lower.
From PublicBeta Require FourRows.
From ProjectedWF Require SameW.
From TreePilot Require Complete.
From BetaSupply Require Replay.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSortGrade ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax
 ArithmeticTermTowerBounds ArithmeticNumericFiniteModel ArithmeticModelCarrier ArithmeticParallelPassObservation
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticDigitBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation U := (unary TSort).
Local Abbreviation ap := (binary TApp).
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation stored := CallerEdge.stored.
Local Lemma zero_code_ren f : rn f (nc 0) = nc 0. Proof. reflexivity. Qed.

Lemma physical_tree G K R c j (input_model : derives G (model K R (Succ K)))
 (tree : derives G (fact R (Succ K) Tree [c;j])) : derives G (stored K j).
Proof.
 apply CallerEdge.allocate. intros J f S M move dm pm.
 pose proof (move _ input_model) as source_row. rewrite model_rename in source_row.
 pose proof (move _ tree) as tr. rewrite fact_rename in tr.
 eapply CutProjection.project; [exact dm|exact pm|].
 eapply ArithmeticModelCarrier.original_fact; [apply reflexive|exact source_row|exact dm|exact tr].
Qed.

Lemma with_grade G H S n a Z (input_model : derives G (model H S (Succ H)))
 (scope : derives G (fact S (Succ H) Scope [n;U a]))
 (use : forall J f av, ArithmeticSourceModelWitnesses.extends G J f ->
    derives J (fact (rn f S) (Succ (rn f H)) Natural [rn f a;av]) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 pose (p := ArithmeticHereditaryNormalSetup.HereditaryNormalParameters H Zero Zero Zero S Zero Zero Zero).
 eapply ex_elim; [exact (ArithmeticReadbackSortGrade.scoped G p n a input_model scope)|].
 eapply (use _ Datatypes.S (Var 0)); [apply ArithmeticSourceModelWitnesses.under_binder|].
 eapply and_right;apply here.
Qed.

Local Ltac moved m h :=
 let hh := fresh in pose proof (m _ h) as hh;
 rewrite ?model_rename, ?Complete.projected_ren, ?Complete.member_ren, ?fact_rename,
   ?StoredRows.stored_ren in hh;
 cbn [map rename_formula rename_term] in hh;
 rewrite ?ArithmeticTypedSourceTreeViews.tj_rename, ?ArithmeticBinaryConstructors.binary_rename,
   ?ArithmeticArgumentPruning.unary_rename, ?zero_code_ren, ?Seed.pad_ren,
   ?ArithmeticTermTowerBounds.iterate_rename in hh;
 exact hh.

Lemma sort_from_context G Q K V R H S d D n a av X T
 (source : derives G (stored K (tj d D X T))) (fit : derives G (Le K Q))
 (input_model : derives G (model V R (Succ V))) (num : derives G (fact R (Succ V) Natural [d;n]))
 (ctx : derives G (fact R (Succ V) Context [n;D]))
 (grade_table : derives G (model H S (Succ H))) (grade : derives G (fact S (Succ H) Natural [a;av]))
 (cost : derives G (Le a Q)) : derives G (stored (Seed.pad Q) (tj d D (U a) (U (nc 0)))).
Proof.
 destruct (FourRows.prices _ _ _ _ _ _ source) as [[[hd hD] _] _].
 pose (extend := fun x (h:derives G (Le x K)) => transitive _ _ _ _ h fit).
 pose (depth := transitive _ _ _ _ (ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ input_model
   (and_left _ _ _ num) (and_right _ _ _ num)) (extend _ hd)).
 pose (value := transitive _ _ _ _ (ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ grade_table
   (and_left _ _ _ grade) (and_right _ _ _ grade)) cost).
 apply CallerEdge.allocate. intros J f P M move dm pm.
 rewrite Seed.pad_ren in dm,pm |- *.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename,
   zero_code_ren.
 pose proof (move _ source) as source_row. rewrite StoredRows.stored_ren,ArithmeticTypedSourceTreeViews.tj_rename in source_row.
 pose (row := StoredRows.retrieve _ _ _ _ _ _ source_row dm pm
    (transitive _ _ _ _ (move _ fit) (RetainedCut.Seed.start J (rn f Q) (Succ Zero)))).
 eapply Seed.sort_row with (n:=rn f n) (av:=rn f av).
 - exact dm.
 - exact pm.
 - eapply FourRows.natural; [moved move input_model|exact dm|moved move num|moved move (extend _ hd)].
 - eapply Lower.context; [moved move input_model|exact dm|moved move depth|moved move (extend _ hD)|moved move ctx].
 - eapply FourRows.natural; [moved move grade_table|exact dm|moved move grade|moved move cost].
 - exact (SameW.typing_wf _ _ _ _ _ _ _ _ dm pm row).
 - intros [|[|[|[|[|[|i]]]]]];cbn [SubstRules.assign nth];
     first [moved move (extend _ hd)|moved move (extend _ hD)|moved move depth|
            moved move cost|moved move value|apply zero|destruct i;apply zero].
Qed.

Definition price K := Seed.pad (it 28 K).
Lemma adjacent_budget G K v (small : derives G (Le K (it 165 v))) :
 derives G (Le (price K) (it 207 v)).
Proof.
 eapply transitive; [apply Seed.ceiling|].
 change 207 with (42+165). rewrite ArithmeticTermTowerBounds.iterate_add.
 exact (ArithmeticTermTowerBounds.monotone 42 _ _ _ small).
Qed.

Theorem from_application G K V R p d D n f u T a
 (source : derives G (stored K (tj d D (ap f u) T)))
 (input_model : derives G (model V R (Succ V))) (dn : derives G (fact R (Succ V) Natural [d;n]))
 (ctx : derives G (fact R (Succ V) Context [n;D])) (scope : derives G (fact R (Succ V) Scope [n;u]))
 (frame : derives G (ArithmeticParallelPassObservation.frame p))
 (obs : derives G (ArithmeticParallelPassObservation.obs p n u (U a))) :
 derives G (stored (price K) (tj d D (U a) (U (nc 0)))).
Proof.
 destruct (FourRows.prices _ _ _ _ _ _ source) as [[[hd _] hfu] _].
 pose (hn := transitive _ _ _ _ (ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ input_model
   (and_left _ _ _ dn) (and_right _ _ _ dn)) hd).
 pose (hu := PassCast.right _ _ _ _ (PassCast.right _ _ _ _ hfu)).
 eapply (Replay.observed G (it 2 K) V R p n u (U a)); [exact input_model|exact scope|
   apply ArithmeticTermTowerBounds.sum_bound;assumption|exact frame|exact obs|].
 intros J g H S m sm result budget.
 rewrite ArithmeticArgumentPruning.unary_rename in result,budget.
 pose (ha := PassCast.right _ _ _ _ (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _) budget)).
 eapply (with_grade _ _ _ _ _ _ sm result). intros L h av more grade.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (j := fun i => h (g i)). pose (both := ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 unfold price. rewrite StoredRows.stored_ren,Seed.pad_ren,ArithmeticTermTowerBounds.iterate_rename,
   ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename,zero_code_ren.
 eapply sort_from_context.
 - moved both source.
 - apply ArithmeticTermTowerBounds.increasing.
 - moved both input_model.
 - moved both dn.
 - moved both ctx.
 - moved more sm.
 - rewrite !rename_term_comp in grade. exact grade.
 - pose proof (more _ ha) as b. cbn [rename_formula] in b.
   rewrite !ArithmeticTermTowerBounds.iterate_rename,!rename_term_comp in b. exact b.
Qed.
Print Assumptions from_application.
Print Assumptions adjacent_budget.
