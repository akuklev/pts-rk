(** A paid recursive call returns one normal endpoint of its actual history.
    Its source chart certifies the call. The endpoint and history survive a
    change of chart in the same window and destination checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticSourceModelWitnesses
 ArithmeticParallelPassBounds ArithmeticProjectedSweepTerms ArithmeticProjectedSweepWindow ArithmeticTermTowerBounds
 ArithmeticFusedDomainQuotation ArithmeticGreedyLocalPrice ArithmeticFusedZeroBinderPrice ArithmeticSourceTypedEndpoint
 ArithmeticPolynomialWorkerScope ArithmeticRawNormalRecovery ArithmeticScopeCarrier ArithmeticCheckerProgram
 ArithmeticDevelopedCompactPackage.

Module ArithmeticDevelopedTerminalRow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation up := ArithmeticClauseFormula.up.
Local Abbreviation normal := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation history := ArithmeticNormalHistorySyntax.history.
Local Abbreviation storage := ArithmeticNormalHistorySyntax.storage.
Local Abbreviation runs := ArithmeticParallelPassBounds.runs.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation funded := ArithmeticDevelopedCompactPackage.funded.
Local Opaque iterate.

Definition witnesses_bound M := Add M (storage (runs M)).
Definition endpoint K M Q n raw d z H :=
 And (history (runs M) Q n raw z d H) (And (Le (Add n z) M) (normal K n z)).
Definition terminal K M Q n raw d :=
 ArithmeticBoundedQuantifierBlocks.exists_block 2 (witnesses_bound M)
   (endpoint (up_parameters 2 K) (up 2 M) (up 2 Q) (up 2 n) (up 2 raw) (up 2 d) (Var 1) (Var 0)).

Lemma endpoint_ren K M Q n raw d z H f :
 rename_formula f (endpoint K M Q n raw d z H) =
 endpoint (rename_parameters f K) (rn f M) (rn f Q) (rn f n) (rn f raw) (rn f d) (rn f z) (rn f H).
Proof. unfold endpoint; cbn [rename_formula rename_term].
 rewrite ArithmeticNormalHistorySyntax.history_rename, ArithmeticParallelPassBounds.runs_rename,
   ArithmeticHereditaryNormalSyntax.normal_rename; reflexivity. Qed.
Lemma endpoint_sub K M Q n raw d z H f :
 subst_formula f (endpoint K M Q n raw d z H) =
 endpoint (subst_parameters f K) (st f M) (st f Q) (st f n) (st f raw) (st f d) (st f z) (st f H).
Proof. unfold endpoint; cbn [subst_formula subst_term].
 rewrite ArithmeticNormalHistorySyntax.history_subst, ArithmeticParallelPassBounds.runs_subst,
   ArithmeticHereditaryNormalSyntax.normal_subst; reflexivity. Qed.
Lemma terminal_bounded K M Q n raw d : bounded (terminal K M Q n raw d).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded, bounded_and;
 [apply ArithmeticNormalHistorySyntax.history_bounded|apply bounded_and;[apply bounded_le|apply ArithmeticHereditaryNormalSyntax.normal_bounded]]. Qed.
Lemma terminal_ren K M Q n raw d f : rename_formula f (terminal K M Q n raw d) =
 terminal (rename_parameters f K) (rn f M) (rn f Q) (rn f n) (rn f raw) (rn f d).
Proof. unfold terminal,witnesses_bound; rewrite ArithmeticBoundedClauseSyntax.block_rename, endpoint_ren,
  up_parameters_rename, !ArithmeticBoundedClauseSyntax.up_rename.
 cbn [rename_term]; rewrite ArithmeticNormalHistorySyntax.storage_rename, ArithmeticParallelPassBounds.runs_rename; reflexivity. Qed.
Lemma terminal_sub K M Q n raw d f : subst_formula f (terminal K M Q n raw d) =
 terminal (subst_parameters f K) (st f M) (st f Q) (st f n) (st f raw) (st f d).
Proof. unfold terminal,witnesses_bound; rewrite ArithmeticGroundHornSyntax.block_subst, endpoint_sub,
  up_parameters_subst, !ArithmeticGroundHornSyntax.lifted_up.
 cbn [subst_term]; rewrite ArithmeticNormalHistorySyntax.storage_subst, ArithmeticParallelPassBounds.runs_subst; reflexivity. Qed.

Lemma pack G K M pass n raw d z H (trace : derives G (ArithmeticProjectedSweepTerms.result M pass n raw d z H))
 (nf : derives G (normal K n z)) : derives G (terminal K M (pass 4) n raw d).
Proof.
 pose (path := and_left _ _ _ trace). pose (size := and_right _ _ _ trace).
 pose (a := fun i : nat => match i with 0 => H | _ => z end).
 apply (ArithmeticWitnessAssignments.witnesses G 2 (witnesses_bound M) _ a).
 - intros [|[|i]] hi; unfold a,witnesses_bound; try lia.
   + eapply transitive; [exact (ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ path)|apply ArithmeticDigitBounds.extend_left].
   + eapply transitive; [eapply transitive; [apply ArithmeticDigitBounds.extend_left|exact size]|apply ArithmeticAdditionCancellation.extend_right].
 - rewrite endpoint_sub, parameters_assign, !ArithmeticLocalAssignments.assign_up.
   exact (and_intro _ _ _ path (and_intro _ _ _ size nf)).
Qed.

Lemma open_terminal G K M pass n raw d goal (row : derives G (terminal K M (pass 4) n raw d))
 (use : forall J f z H, ArithmeticSourceModelWitnesses.extends G J f ->
   derives J (ArithmeticProjectedSweepTerms.result (rn f M) (ArithmeticParallelPassBounds.acted f pass)
         (rn f n) (rn f raw) (rn f d) z H) ->
   derives J (normal (rename_parameters f K) (rn f n) z) -> derives J (rename_formula f goal)) : derives G goal.
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2); [|exact row].
 pose (f := fun j => 2+j).
 match goal with |- derives (?A :: ?L) _ =>
   pose (h := here L A); eapply (use (A::L) f (Var 1) (Var 0));
   [apply ArithmeticSourceModelWitnesses.under_block
   |exact (and_intro _ _ _ (and_left _ _ _ h) (and_left _ _ _ (and_right _ _ _ h)))
   |exact (and_right _ _ _ (and_right _ _ _ h))] end.
Qed.

(** Shrink the endpoint's scope and normality into the already funded checker.
    The table used to establish normality can be larger than that checker. *)
Lemma in_window G K N v n z (mk : derives G (conditions K)) (mn : derives G (conditions N))
 (cash : derives G (funded v K)) (size : derives G (Le (Add n z) (dst v)))
 (nf : derives G (normal N n z)) : derives G (normal K n z).
Proof.
 pose (M := dst v).
 pose (dn := transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G n z) size).
 pose (dz := transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n z) size).
 assert (scope_paid : derives G (Le (ArithmeticPolynomialWorkerScope.capacity M) (syntax_bound K))).
 { eapply transitive; [apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticPolynomialWorkerScope.capacity_subst
      ArithmeticSourceTypedEndpoint.scope_height); apply reflexive|].
   unfold M,dst; rewrite <- iterate_add. eapply transitive; [apply (height_monotone _ 850);lia|exact (and_left _ _ _ cash)]. }
 assert (normal_paid : derives G (Le (ArithmeticFusedDomainQuotation.small M) (normal_bound K))).
 { pose (cost := height (ArithmeticFusedDomainQuotation.small (Var 0))).
   eapply transitive; [apply (ArithmeticFusedZeroBinderPrice.one _ cost ArithmeticGreedyLocalPrice.small_sub eq_refl);apply reflexive|].
   unfold M,dst; rewrite <- iterate_add. eapply transitive; [apply (height_monotone _ 850); unfold cost;vm_compute;lia|exact (and_right _ _ _ cash)]. }
 eapply (ArithmeticRawNormalRecovery.recover G true); [exact (normal_model _ _ mn)|exact (original_model _ _ mk)|
 exact (normal_model _ _ mk)|exact normal_paid|exact nf| |exact (ArithmeticScopeCarrier.field_limit _ M n z dn dz)].
 exact (ArithmeticPolynomialWorkerScope.from_normal G N M _ _ n z mn (original_model _ _ mk) scope_paid dn dz nf).
Qed.
End ArithmeticDevelopedTerminalRow.
Print Assumptions ArithmeticDevelopedTerminalRow.terminal_bounded.
Print Assumptions ArithmeticDevelopedTerminalRow.in_window.
