(** Expose the actual seed and table-code bounds of the changed classifier.
    The selected stamp and offset tables are used locally. The next source
    records the four witnesses of the observer's existing model package. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainSyntax
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourceWeakening
 ArithmeticTypingShiftAllModels ArithmeticTypingShiftModelSyntax ArithmeticTypingShiftModelLimits ArithmeticTypingShiftSetup
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticRankStampWitness ArithmeticSelectedStampPrefixSupply
 ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarationTransport ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampSupply ArithmeticGreedyClassifierGrades ArithmeticCapturedBetaEndpoint ArithmeticSourceLocations.
Module ArithmeticDevelopedClassifierTables.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters.
Local Abbreviation up := ArithmeticClauseFormula.up. Local Abbreviation fp := ArithmeticGreedyClassifierGrades.footprint.
Local Abbreviation output := ArithmeticTypingShiftModelLimits.output_limit. Local Abbreviation aux := ArithmeticTypingShiftModelLimits.typing_limit.
Local Abbreviation source := ArithmeticSelectedDeclarationTransport.source. Local Abbreviation inputs := ArithmeticSelectedDeclarationHead.inputs.
Local Abbreviation incl := ArithmeticTypedSourceTransfer.includes. Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation ss := ArithmeticTypingShiftSetup.rename_parameters. Local Abbreviation os := ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation shifts := ArithmeticTypingShiftModelLimits.instance.
Definition head P := ArithmeticSelectedStampPrefixSupply.headroom (shifts (fp P) Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero Zero) P.
Definition bill P := Add (fp P) (head P).
Lemma head_ren P f : rn f (head P) = head (rm f P).
Proof.
 unfold head,ArithmeticSelectedStampPrefixSupply.headroom;cbn [rename_term ArithmeticTypingShiftSetup.out_bound ArithmeticTypingShiftSetup.out_aux_bound shifts].
 rewrite ArithmeticTypingShiftModelLimits.output_limit_rename,ArithmeticTypingShiftModelLimits.typing_limit_rename;reflexivity.
Qed.
Lemma bill_ren P f : rn f (bill P) = bill (rm f P).
Proof. unfold bill;cbn [rename_term];rewrite head_ren;reflexivity. Qed.

Local Definition concrete S1 := ArithmeticTypingShiftSetup.out_bound S1 = output (ArithmeticTypingShiftSetup.src_bound S1) /\
                                ArithmeticTypingShiftSetup.out_aux_bound S1 = aux (ArithmeticTypingShiftSetup.src_bound S1).
Local Definition tail G B R N goal (package : derives G (ArithmeticTypingShiftModelSyntax.package B R N))
 (use : forall J f S1, mv G J f -> ArithmeticTypingShiftSetup.src_bound S1=rn f B -> concrete S1 ->
    derives J (ArithmeticTypingShiftSetup.conditions S1) -> derives J (rename_formula f goal)) : derives G goal.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact package];unfold ArithmeticQuantifierBlocks.raise.
 eapply (use _ (fun i=>9+i) (shifts (up 9 B) (up 9 R) (up 9 N) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)));
 [apply ArithmeticSourceModelWitnesses.under_block|reflexivity|split;reflexivity|apply here].
Defined.
Local Definition shift G B goal
 (use : forall J f S1, mv G J f -> ArithmeticTypingShiftSetup.src_bound S1=rn f B -> concrete S1 ->
    derives J (ArithmeticTypingShiftSetup.conditions S1) -> derives J (rename_formula f goal)) : derives G goal.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticTypingShiftAllModels.construct G B)];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |- derives (?F::?L) _ => pose (more:=ArithmeticSourceModelWitnesses.under_block 2 G (ArithmeticTypingShiftAllModels.storage B) F) end.
 eapply (tail _ (up 2 B) (Var 1) (Var 0));[apply here|].
 intros J f S1 next equal exact0 ms;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply use;[exact (ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)|unfold up in equal;rewrite rename_term_comp in equal;exact equal|exact exact0|exact ms].
Defined.

Local Lemma prefix G P goal (mp : derives G (conditions P))
 (use : forall J f S1 F, mv G J f -> derives J (inputs S1 F (rm f P)) -> derives J (ArithmeticSelectedDeclarationTransport.frame F (rm f P)) ->
     syntax_bound (source F) = head (rm f P) -> derives J (rename_formula f goal)) : derives G goal.
Proof.
 eapply (shift G (fp P));intros J g S1 more base0 [out0 aux0] ms.
 pose (Y := rm g P). pose (my := ltac:(lift more mp conditions_rename) : derives J (conditions Y)).
 pose (include := ArithmeticSelectedStampPrefixSupply.base J S1 Y my ms base0).
 assert (literal : ArithmeticSelectedStampPrefixSupply.headroom S1 Y = head Y).
 { unfold head,ArithmeticSelectedStampPrefixSupply.headroom;rewrite out0,aux0,base0;reflexivity. }
 eapply (ArithmeticSelectedStampPrefixSupply.offset J (ArithmeticSelectedStampPrefixSupply.headroom S1 Y) (normal_bound Y)).
 intros H f F next cash amount mf;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (Y1 := rm f Y).
 pose proof (next _ include) as inc;rewrite ArithmeticTypedSourceTransfer.includes_rename,ArithmeticTypedSourceWeakening.source_rename in inc.
 pose (ready := ArithmeticSelectedStampPrefixSupply.ready H (ss f S1) F Y1 ltac:(lift next my conditions_rename)
      ltac:(lift next ms ArithmeticTypingShiftSetup.conditions_rename) mf inc cash amount).
 pose (equal := ArithmeticCapturedBetaEndpoint.model_comp P g f).
 unfold Y1,Y in ready;rewrite equal in ready.
 eapply (use H _ (ss f S1) F (ArithmeticSourceStageSelection.compose _ _ _ _ _ more next));[exact (and_left _ _ _ ready)|exact (and_right _ _ _ ready)|].
 change (ArithmeticTypingOffsetParameters.src_bound F = head (rm (fun j=>f (g j)) P));rewrite cash,literal,head_ren.
 unfold Y;rewrite equal;reflexivity.
Qed.

Definition stored w r n t h := And (Le r w) (And (Le n w) (And (Le t w) (Le h w))).

Theorem at_head G P goal (mp : derives G (conditions P))
 (use : forall J f X S F S1 r n t h, mv G J f -> derives J (inputs S F (rm f P)) ->
    derives J (incl (rm f P) (obs X)) -> derives J (incl (source F) (obs X)) -> derives J (ArithmeticSelectedStampLeaves.ready X) ->
    derives J (inputs S1 (ArithmeticSelectedStampWitness.prefixes X) (obs X)) ->
    obs X = ArithmeticTypedModelSyntax.instance (bill (rm f P)) r n t h ->
    derives J (stored (ArithmeticTypedModelSyntax.storage (bill (rm f P))) r n t h) ->
    derives J (rename_formula f goal)) : derives G goal.
Proof.
 eapply (prefix G P goal mp);intros J f S F more setup offset amount.
 pose (P1 := rm f P).
 eapply (ArithmeticSourceModelWitnesses.with_model J (bill P1));intros H g O N T I next bo bn bt bi mm.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (M := ArithmeticTypedModelSyntax.instance (rn g (bill P1)) O N T I).
 pose (m1 := ltac:(lift more mp conditions_rename) : derives J (conditions P1)).
 pose (sm := ArithmeticGreedyClassifierGrades.inclusion H (rm g P1) (rn g (bill P1)) O N T I
     ltac:(lift next m1 conditions_rename) mm (next _ (ArithmeticAdditionCancellation.extend_right J (fp P1) (head P1)))).
 pose (S1 := ss g S). pose (F1 := os g F). pose (fg := fun j=>g(f j)).
 pose proof (next _ setup) as setup1;rewrite ArithmeticSelectedDeclarationHead.inputs_ren,ArithmeticCapturedBetaEndpoint.model_comp in setup1.
 clearbody sm;unfold P1 in sm;rewrite ArithmeticCapturedBetaEndpoint.model_comp in sm.
 assert (fm : derives H (incl (source F1) M)).
 { pose proof (next _ offset) as row;rewrite ArithmeticSelectedDeclarationTransport.frame_ren in row.
   pose (wf := and_left _ _ _ row).
   assert (low : derives H (Le (syntax_bound (source F1)) (rn g (bill P1)))).
   { change (derives H (Le (rn g (syntax_bound (source F))) (rn g (bill P1))));rewrite amount.
     exact (next _ (ArithmeticDigitBounds.extend_left J (fp P1) (head P1))). }
   apply and_intro;[|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mm)|apply and_intro]].
   - apply and_intro;[exact (ArithmeticTypingOffsetSetup.source_original _ _ wf)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ wf)].
   - exact (transitive _ _ _ _ low (ArithmeticTypedModelSyntax.syntax_cover H _)).
   - exact (transitive _ _ _ _ low (ArithmeticTypedModelSyntax.normal_cover H _)). }
 eapply (ArithmeticSelectedStampSupply.supply H M _ mm).
 intros V k S2 U R W B last Mk ready hdr _ _;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (X := ArithmeticSelectedStampWitness.Settings Mk U R W B).
 pose proof (last _ setup1) as at0;rewrite ArithmeticSelectedDeclarationHead.inputs_ren,ArithmeticCapturedBetaEndpoint.model_comp in at0.
 pose proof (last _ sm) as at1;rewrite ArithmeticTypedSourceTransfer.includes_rename,ArithmeticCapturedBetaEndpoint.model_comp in at1.
 pose (combined := ArithmeticSourceStageSelection.compose _ _ _ _ _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ more next) last).
 assert (seed : rn k (rn g (bill P1)) = bill (rm (fun j=>k(fg j)) P)).
 { rewrite !bill_ren;unfold P1;rewrite !ArithmeticCapturedBetaEndpoint.model_comp;reflexivity. }
 eapply (use V _ X (ss k S1) (os k F1) S2 (rn k O) (rn k N) (rn k T) (rn k I) combined at0 at1
      ltac:(lift last fm ArithmeticTypedSourceTransfer.includes_rename) ready hdr).
 - change (rm k M = ArithmeticTypedModelSyntax.instance (bill (rm (fun j=>k(fg j)) P)) (rn k O) (rn k N) (rn k T) (rn k I));unfold M;rewrite ArithmeticTypedModelSyntax.instance_rename,seed;reflexivity.
 - change (derives V (stored (ArithmeticTypedModelSyntax.storage (bill (rm (fun j=>k(fg j)) P))) (rn k O) (rn k N) (rn k T) (rn k I))).
   rewrite <-seed,<-ArithmeticTypedModelSyntax.storage_rename;unfold stored.
   repeat first [exact (last _ bo)|exact (last _ bn)|exact (last _ bt)|exact (last _ bi)|apply and_intro].
Qed.
End ArithmeticDevelopedClassifierTables.
Print Assumptions ArithmeticDevelopedClassifierTables.at_head.
