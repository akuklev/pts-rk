(** Build the lower beta row from the two actual reads. The incoming
    argument's domain grade bounds the worker. The body and its codomain
    may have any grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSyntax ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint
 ArithmeticSourceBinderOffsets ArithmeticNeutralClassifierReadback ArithmeticTypedSourcePackets
 ArithmeticCapturedLowerEntry ArithmeticCapturedDependentApplication ArithmeticParallelPassBounds
 ArithmeticTypedSourceTransfer ArithmeticGreedyClassifierGrades ArithmeticTypedModelSyntax
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCapturedBetaEndpoint
 ArithmeticFusedOuterSourceSelect ArithmeticFusedOuterRootOutput ArithmeticFusedOuterRootSelect
 ArithmeticFusedOuterRootIdentity ArithmeticFusedOuterCapturedEndpoint ArithmeticFusedOuterApplication
 ArithmeticFusedContractedPriceDestination ArithmeticFusedFutureFrameEntries ArithmeticFusedOuterRootNames
 ArithmeticTypedLiftSetup ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticSingleModelSelection ArithmeticTypedSingleModelLimits
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticGuardedArgumentSelection
 ArithmeticGuardedReadbackEndpoint ArithmeticGuardedArgumentEndpoint.
Module ArithmeticFusedMarkedCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act := ArithmeticParallelPassBounds.acted.
Local Abbreviation xt := (binary GExtend).
Local Abbreviation srt := (unary TSort).
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation arg := ArithmeticSourceBinderOffsets.input.
Local Abbreviation val := ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation pair P := (ArithmeticNeutralClassifierReadback.pair (syntax_bound P) (syntax_table P) (normal_bound P) (normal_table P)).
Local Abbreviation inc := ArithmeticTypedSourceTransfer.includes.
Local Abbreviation row := ArithmeticCapturedLowerEntry.row.
Local Abbreviation src := ArithmeticTypedSingleSetup.source.
Local Abbreviation one := (Succ Zero).
Local Abbreviation target := ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation typing := ArithmeticTypedEnvironmentSyntax.typing.

Definition inputs P (s:nat->term) t x h y j :=
 And (arg P (s 0) (s 1) (s 2) (s 3) (s 7) (s 8))
 (And (typed P (Succ (s 0)) (xt (s 1) (s 3)) t (s 4))
 (And (typed P (Succ (s 0)) (xt (s 1) (s 3)) (s 4) (srt (s 9)))
 (And (val P (s 9) (s 10))
 (And (pair P (s 0) (s 2) t (s 5) x h) (pair P (s 0) (s 2) (s 4) (s 6) y j))))).
Lemma inputs_ren P s t x h y j f : rename_formula f (inputs P s t x h y j) =
 inputs (rename_parameters f P) (act f s) (rn f t) (rn f x) (rn f h) (rn f y) (rn f j).
Proof.
 unfold inputs,val; cbn [rename_formula]; rewrite ArithmeticSourceBinderOffsets.input_ren,
 !ArithmeticFusedCompactVariableOrigin.typed_ren, ArithmeticBinaryConstructors.binary_rename,
 ArithmeticArgumentPruning.unary_rename, fact_rename, !ArithmeticNeutralClassifierReadback.pair_ren; reflexivity.
Qed.

Lemma pair_up G P M n a t v x h (incl:derives G (inc P M)) (p:derives G (pair P n a t v x h)):
 derives G (pair M n a t v x h).
Proof.
 apply and_intro; [eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute); [exact incl|exact (and_left _ _ _ p)]|
 eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN); [exact incl|exact (and_right _ _ _ p)]].
Qed.

Lemma assemble G P M s t x h y j (incl:derives G (inc P M)) (p:derives G (inputs P s t x h y j))
 (out:derives G (target M (s 0) (s 1) (s 5) (s 6) (s 9))):
 derives G (row M s t x h y j).
Proof.
 pose (a := and_left _ _ _ p). pose (b := and_right _ _ _ p).
 unfold row; apply and_intro; [apply (ArithmeticCapturedDependentApplication.typed_up _ P _ _ _ _ _ incl); field a|].
 apply and_intro; [apply (ArithmeticCapturedDependentApplication.typed_up _ P _ _ _ _ _ incl); field a|].
 apply and_intro; [apply (ArithmeticCapturedDependentApplication.typed_up _ P _ _ _ _ _ incl); field b|].
 apply and_intro; [apply (ArithmeticCapturedDependentApplication.typed_up _ P _ _ _ _ _ incl); field b|].
 apply and_intro; [exact (and_right _ _ _ (and_right _ _ _ out))|].
 apply and_intro; [field out|].
 apply and_intro; [apply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ incl); field a|].
 apply and_intro; [apply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ incl); field b|].
 apply and_intro; apply (pair_up _ P _ _ _ _ _ _ _ incl); field b.
Qed.

Definition use G P (s:nat->term) t x h y j Z := forall J f M, mv G J f ->
 derives J (conditions M) -> derives J (inc (rename_parameters f P) M) ->
 derives J (row M (act f s) (rn f t) (rn f x) (rn f h) (rn f y) (rn f j)) ->
 derives J (typing M (rn f (s 0)) (rn f (s 1)) (rn f (s 5)) (rn f (s 6))) ->
 derives J (rename_formula f Z).

Lemma use_up G J f P s t x h y j Z (m:mv G J f) (go:use G P s t x h y j Z):
 use J (rename_parameters f P) (act f s) (rn f t) (rn f x) (rn f h) (rn f y) (rn f j) (rename_formula f Z).
Proof.
 intros K g M more cfg incl observed body. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in incl. unfold act in body; rewrite !rename_term_comp in body.
 unfold row,act in observed; repeat rewrite rename_term_comp in observed.
 eapply go; [exact (ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)|exact cfg|exact incl|exact observed|exact body].
Qed.

Local Abbreviation width := ArithmeticGreedyClassifierGrades.footprint.
Local Abbreviation physical := ArithmeticFusedOuterRootNames.physical_root.
Local Abbreviation endpoint := ArithmeticFusedOuterRootOutput.input.
Local Abbreviation output := ArithmeticFusedOuterRootOutput.output.
Local Abbreviation selected := ArithmeticFusedOuterRootOutput.selected.
Local Abbreviation interp := ArithmeticFusedFutureFrameEntries.interpretation.

Lemma at_output G H K s t x h y j I Z
 (p:derives G (inputs (src H) s t x h y j))
 (start:derives G (endpoint H (s 0) (s 1) (s 3) (s 2) (s 7) (s 8) I t (s 4) (s 9)))
 (paid:derives G (selected K))
 (actual:derives G (output K (s 0) (s 1) (xt I (s 2)) t (s 4) (s 9)))
 (go:use G (src H) s t x h y j Z): derives G Z.
Proof.
 pose (ms := ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ (and_left _ _ _ start))).
 pose (mi := ArithmeticFusedContractedPriceDestination.high_model _ _ paid).
 pose (w := Add (width (src H)) (width (interp K))).
 eapply (ArithmeticSourceModelWitnesses.with_model G w).
 intros J f R N T A m _ _ _ _ big.
 pose (M := ArithmeticTypedModelSyntax.instance (rn f w) R N T A).
 pose (left := ArithmeticGreedyClassifierGrades.inclusion J (rename_parameters f (src H)) (rn f w) R N T A
   ltac:(lift m ms conditions_rename) big (ArithmeticAdditionCancellation.extend_right J _ _)).
 pose (right := ArithmeticGreedyClassifierGrades.inclusion J (rename_parameters f (interp K)) (rn f w) R N T A
   ltac:(lift m mi conditions_rename) big (ArithmeticDigitBounds.extend_left J _ _)).
 rewrite ArithmeticFusedFutureFrameEntries.interp_ren in right.
 pose proof (m _ p) as p1; rewrite inputs_ren in p1.
 pose proof (m _ actual) as out; rewrite ArithmeticFusedOuterRootOutput.output_ren,ArithmeticBinaryConstructors.binary_rename in out.
 pose (inp := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ p1)))).
 pose (done0 := ArithmeticFusedOuterCapturedEndpoint.conclude J (ArithmeticTypedSingleSetup.rename_parameters f H)
   (ArithmeticFusedFutureFrameEntries.move_setup f K) M (rn f (s 0)) (rn f (s 1)) (rn f (s 3)) (rn f (s 2))
   (rn f (s 7)) (rn f (s 8)) (rn f I) (rn f t) (rn f (s 4)) (rn f (s 9)) (rn f (s 5)) (rn f (s 6))
   (rn f x) (rn f h) (rn f y) (rn f j) ltac:(lift m start ArithmeticFusedOuterRootOutput.input_ren)
   ltac:(lift m paid ArithmeticFusedOuterRootOutput.selected_ren) right (and_left _ _ _ inp) (and_right _ _ _ inp) out).
 exact (go J f M m big left (assemble _ _ M _ _ _ _ _ _ left p1 done0) (and_left _ _ _ done0)).
Qed.

Lemma at_identity G H s t x h y j I Z
 (p:derives G (inputs (src H) s t x h y j))
 (start:derives G (endpoint H (s 0) (s 1) (s 3) (s 2) (s 7) (s 8) I t (s 4) (s 9)))
 (go:use G (src H) s t x h y j Z): derives G Z.
Proof.
 eapply (ArithmeticFusedOuterRootSelect.choose_tables G H (s 0) (s 1) (s 3) (s 2) I Zero).
 intros J f m W maps tabs R N q U V E K price paid.
 pose proof (m _ start) as begin0; rewrite ArithmeticFusedOuterRootOutput.input_ren in begin0.
 pose (run := ArithmeticFusedOuterRootOutput.compute ArithmeticFusedOuterApplication.physical J
   (ArithmeticTypedSingleSetup.rename_parameters f H) (rn f (s 0)) (rn f (s 1)) (rn f (s 3)) (rn f (s 2))
   (rn f (s 7)) (rn f (s 8)) (rn f I) Zero W maps tabs R N q U V (rn f t) (rn f (s 4)) (rn f (s 9)) begin0 paid).
 apply (at_output J (ArithmeticTypedSingleSetup.rename_parameters f H) K (act f s)
   (rn f t) (rn f x) (rn f h) (rn f y) (rn f j) (rn f I)); [lift m p inputs_ren|exact begin0|exact paid|exact run|].
 exact (use_up _ _ _ _ _ _ _ _ _ _ _ m go).
Qed.

Theorem rank_one G P s t x h y j Z
 (mp:derives G (conditions P)) (p:derives G (inputs P s t x h y j))
 (low:derives G (Le (s 8) one)) (go:use G P s t x h y j Z): derives G Z.
Proof.
 eapply (ArithmeticSingleModelSelection.choose_at G P Z mp).
 intros J f T V IR IV IT IU IA tags m single.
 pose (H := ArithmeticTypedSingleModelLimits.instance (rename_parameters f P) T V IR IV IT IU IA tags).
 pose proof (m _ p) as p1; rewrite inputs_ren in p1.
 eapply (ArithmeticFusedOuterSourceSelect.choose_frame J H (rn f (s 0)) (rn f (s 1))
   (rn f (s 3)) (rn f (s 2)) (rn f (s 7)) (rn f (s 8))); [exact single|exact (and_left _ _ _ p1)|exact (m _ low)|].
 intros K g more I limit frame.
 pose proof (more _ p1) as p2; rewrite inputs_ren in p2.
 pose (s2 := act g (act f s)). pose (H2 := ArithmeticTypedSingleSetup.rename_parameters g H).
 eapply (at_identity K H2 s2 (rn g (rn f t)) (rn g (rn f x)) (rn g (rn f h)) (rn g (rn f y)) (rn g (rn f j)) I).
 - exact p2.
 - apply and_intro; [lift more single ArithmeticTypedSingleSetup.conditions_rename|apply and_intro; [exact frame|]].
   pose (body := and_left _ _ _ (and_right _ _ _ p2)).
   pose (classifier := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ p2))).
   repeat first [field body|field classifier|apply and_intro].
 - exact (use_up _ _ _ _ _ _ _ _ _ _ _ more (use_up _ _ _ _ _ _ _ _ _ _ _ m go)).
Qed.
Theorem guarded G P s t x h y j Z
 (mp:derives G (conditions P)) (p:derives G (inputs P s t x h y j))
 (guard:derives G (Imp (ArithmeticTypedEnvironmentSyntax.lambda (s 2)) (Le (s 8) Zero)))
 (go:use G P s t x h y j Z): derives G Z.
Proof.
 pose (charge := ArithmeticGuardedArgumentSelection.size P (s 0) (s 1) (s 3) t (s 4) (s 2) (s 9)).
 pose (w := Add (width P) charge).
 eapply (ArithmeticSourceModelWitnesses.with_model G w); intros J f R N T A m _ _ _ _ big.
 pose (P1 := rename_parameters f P). pose (M := ArithmeticTypedModelSyntax.instance (rn f w) R N T A).
 pose (left := ArithmeticGreedyClassifierGrades.inclusion J P1 (rn f w) R N T A
   ltac:(lift m mp conditions_rename) big (ArithmeticAdditionCancellation.extend_right J _ _)).
 pose proof (m _ p) as p1; rewrite inputs_ren in p1.
 pose proof (m _ guard) as safe; cbn [rename_formula] in safe; rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in safe.
 pose (a := and_left _ _ _ p1). pose (b := and_right _ _ _ p1).
 pose (aa := and_left _ _ _ (and_right _ _ _ a)). pose (au := and_left _ _ _ a).
 assert (out:derives J (target M (rn f (s 0)) (rn f (s 1)) (rn f (s 5)) (rn f (s 6)) (rn f (s 9)))).
 { eapply (ArithmeticGuardedReadbackEndpoint.at_destination J P1 M (rn f (s 0)) (rn f (s 1)) (rn f (s 3)) (rn f (s 2)) (rn f (s 7)) (rn f (s 8))
     (rn f t) (rn f (s 4)) (rn f (s 9)) (rn f (s 5)) (rn f (s 6)) (rn f x) (rn f h) (rn f y) (rn f j));
     [lift m mp conditions_rename|exact big|exact left| | |field b|field b].
   - unfold P1; rewrite <-ArithmeticGuardedArgumentSelection.size_ren. fold charge.
     unfold ArithmeticGuardedArgumentSelection.funded; apply and_intro; [|apply and_intro].
     + eapply ArithmeticOrderDeductions.transitive; [apply ArithmeticDigitBounds.extend_left|apply ArithmeticTypedModelSyntax.syntax_cover].
     + apply ArithmeticDigitBounds.extend_left.
     + eapply ArithmeticOrderDeductions.transitive; [apply ArithmeticDigitBounds.extend_left|apply ArithmeticTypedModelSyntax.normal_cover].
   - unfold ArithmeticGuardedArgumentEndpoint.input; repeat first [exact aa|exact au|field a|field b|exact safe|apply and_intro]. }
 exact (go J f M m big left (assemble _ _ M _ _ _ _ _ _ left p1 out) (and_left _ _ _ out)).
Qed.
Lemma use_under G P s t x h y j Z A (go:use G P s t x h y j Z):use (A::G) P s t x h y j Z.
Proof. intros J f M m; apply (go J f M (fun F d=>m F (under G A F d))). Qed.

Theorem safe G P s t x h y j Z
 (mp:derives G (conditions P)) (p:derives G (inputs P s t x h y j))
 (guard:derives G (Imp (ArithmeticTypedEnvironmentSyntax.lambda (s 2)) (Le (s 8) one)))
 (go:use G P s t x h y j Z): derives G Z.
Proof.
 eapply or_elim; [apply (ArithmeticDiscreteOrder.compare G (s 8) one)| |].
 - eapply rank_one; [apply under;exact mp|apply under;exact p|apply here|apply use_under;exact go].
 - eapply guarded; [apply under;exact mp|apply under;exact p| |apply use_under;exact go].
   apply imp_intro,false_elim; eapply imp_elim; [apply (ArithmeticDiscreteOrder.successor_impossible _ one)|].
   eapply ArithmeticOrderDeductions.transitive; [apply under,here|eapply imp_elim; [do 2 apply under;exact guard|apply here]].
Qed.
End ArithmeticFusedMarkedCallee.
Print Assumptions ArithmeticFusedMarkedCallee.rank_one.
Print Assumptions ArithmeticFusedMarkedCallee.guarded.
Print Assumptions ArithmeticFusedMarkedCallee.safe.
