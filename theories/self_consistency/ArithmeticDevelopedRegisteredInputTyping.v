(** A selected operator exposes the weakening of its actual product type.
    Consequently the classifier row for its original right child reads
    back to the literal domain of the callee. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticTypingRowDescent
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticWorkerBodyLabelledLambda ArithmeticDevelopedSelectedParentRows ArithmeticDevelopedPhysicalOperandDomain ArithmeticDevelopedRestoredClassifier
 ArithmeticDevelopedCompactPackage ArithmeticDevelopedCertifiedShift ArithmeticDevelopedGapPrice ArithmeticCapturedBinderRows
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticCapturedBetaEndpoint ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticTypedSourceTransfer
 ArithmeticDevelopedRegisteredInputRead ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedPhysicalQueryMotive
 ArithmeticDevelopedSourcePolicy ArithmeticSelectedStampWitness ArithmeticDevelopedFiringDecrease ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum
 ArithmeticDevelopedHistoryClock ArithmeticDevelopedBookedChart ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticRankedOccurrenceInduction ArithmeticTermTowerBounds ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin
 ArithmeticDevelopedRegisteredTyping ArithmeticDevelopedDeclaredComponentGrades ArithmeticDevelopedEnclosingBodyQuery ArithmeticDevelopedRegisteredOperator
 ArithmeticDevelopedSignedMarkedPass ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkTable ArithmeticSelectedStampLeaves
 ArithmeticLiftedPassFunctionality ArithmeticLiftedPassCases ArithmeticLiftedPassProgram ArithmeticLiftedPassAgreementEffects ArithmeticRankedRedexProgram
 ArithmeticDevelopedRegisteredDomain ArithmeticDevelopedDeclarationPolicy ArithmeticTreeDeductions ArithmeticDevelopedPhysicalStructuralRules
 ArithmeticDevelopedRootCallee ArithmeticDevelopedSourceChecks ArithmeticFusedSelectedPathStart ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedSelectedQuerySource ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticDigitBounds ArithmeticOrderDeductions ArithmeticFusedZeroHead ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedDeclarationLink
 ArithmeticOffsetSubstitutionSetup ArithmeticSourceLocations ArithmeticTypedModelSyntax ArithmeticProductFormationRead ArithmeticRankedLookupInterfaces ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticRankStampNodes ArithmeticRankStampRequest ArithmeticDevelopedClassifierTables ArithmeticDevelopedClassifierCost ArithmeticFusedPathDeclarationSquarePrice.
Module ArithmeticDevelopedRegisteredInputTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters. Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rr := ArithmeticParallelPassObservation.ren. Local Abbreviation rf := ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation pi := (binary TPi). Local Abbreviation srt := (unary TSort).
Local Abbreviation ord := ArithmeticTypingRowDescent.carrier. Local Abbreviation stamp := ArithmeticFusedOperandStamp.row.
Local Abbreviation target := ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation funds := ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation scene := ArithmeticFusedOperandScene.scene. Local Abbreviation wk := ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation res := ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation num := ArithmeticTypedSourcePackets.nat_value.

Theorem shifted_operand G Q K F T R budget v p n k D E u fn x W C A B code grade raw script z
 (M:=target F T R)(bank:res G Q K M F T R budget v p)
 (prior:derives G (stamp Q K M F v p (ord Q))) (place:derives G (scene Q F v p n k E D u))
 (cash:derives G (funds v K)) (cut:derives G (Le k n))
 (replace:derives G (ty Q n D u (pi A B))) (caller:derives G (ty Q (Succ n) E fn (pi W C)))
 (link:derives G (wk k (pi A B) (pi W C))) (normal:derives G (nf Q (Succ n) x))
 (operand:derives G (ty Q (Succ n) E x W)) (formed:derives G (ty Q (Succ n) E W (srt code))) (digit:derives G (num Q code grade))
 (physical:derives G (row K n k u x raw script z)) : derives G (typed M n D z A).
Proof.
 pose (mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready bank)).
 pose (mk:=ArithmeticFusedPathDeclarationProductRanks.compact bank).
 pose (size:=and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize bank)).
 pose (norm:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u x raw script z mk
    (ArithmeticFusedPathDeclarationProductRanks.normal bank) (ArithmeticFusedPathDeclarationProductRanks.ksize bank)
    (ArithmeticFusedPathDeclarationProductRanks.paid bank) physical).
 apply and_intro;[|exact norm].
 eapply (ArithmeticDevelopedRestoredClassifier.supply G Q _);intros J f S more ms covers price.
 pose proof (more _ replace) as repl;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in repl.
 pose proof (more _ caller) as call;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in call.
 pose proof (more _ formed) as form;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in form.
 pose proof (more _ link) as l;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in l.
 eapply (ArithmeticDevelopedPhysicalOperandDomain.from_product J (rm f Q) S (rm f K) (rn f v) (rn f n) (rn f k) (rn f D) (rn f E) (rn f u)
   (rn f fn) (rn f W) (rn f C) (rn f A) (rn f B) (srt (rn f code)) _
   ltac:(lift more mq conditions_rename) ms ltac:(lift more mk conditions_rename) covers price repl call form (more _ cut) l (more _ size)
   ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren)).
 intros L j h later dom;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose (fg:=fun i=>j(f i)). pose (both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later).
 pose (rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ both bank).
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in dom.
 pose proof (both _ prior) as earlier;rewrite ArithmeticFusedOperandStamp.row_ren in earlier.
 pose proof (both _ formed) as shape;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in shape.
 eapply (ArithmeticDevelopedSelectedParentRows.typed_at_value (F:=rf fg F) (T:=rn fg T) (R:=rn fg R) rs earlier (rn fg n) (rn fg k) (rn fg E) (rn fg D) (rn fg u) (rn fg x) (rn fg W)
    (rn fg code) (rn fg grade) (rn fg raw) (rn fg script) (rn fg z) (rn fg A) h (rn fg A)).
 - lift both place ArithmeticFusedOperandScene.scene_ren.
 - lift both normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift both operand ArithmeticTypedEnvironmentSyntax.typing_rename.
 - exact shape.
 - pose proof (both _ digit) as num0;unfold ArithmeticTypedSourcePackets.nat_value in *;rewrite ArithmeticCheckerFacts.fact_rename in num0;exact num0.
 - lift both physical ArithmeticCapturedBinderRows.row_ren.
 - exact dom.
Qed.
Local Abbreviation up := ArithmeticClauseFormula.up.
Definition judgment Q M n D z A := And (typed M n D z A)
 (ArithmeticBoundedQuantifierBlocks.exists_block 1 (normal_bound Q)
   (ty (up_parameters 1 Q) (up 1 n) (up 1 D) (up 1 A) (Var 0))).
Lemma judgment_ren Q M n D z A f : rename_formula f (judgment Q M n D z A) =
 judgment (rm f Q) (rm f M) (rn f n) (rn f D) (rn f z) (rn f A).
Proof. unfold judgment;cbn [rename_formula];rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBoundedClauseSyntax.block_rename,
 ArithmeticTypedEnvironmentSyntax.typing_rename,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma judgment_intro G Q M n D z A S0 (value:derives G (typed M n D z A)) (formed:derives G (ty Q n D A S0)) :
 derives G (judgment Q M n D z A).
Proof.
 apply and_intro;[exact value|];eapply (ArithmeticWitnessAssignments.witnesses G 1 _ _ (fun _=>S0)).
 - intros i _;exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 formed).
 - rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact formed.
Qed.
(** A normalized lambda's annotation and both formation grades are available
    to the source checker even when its value was read in the destination. *)
Theorem lambda_grades G Q M n D z T A body goal (mq:derives G (conditions Q))(mm:derives G (conditions M))
 (into:derives G (ArithmeticTypedSourceTransfer.includes Q M)) (received:derives G (judgment Q M n D z T))
 (literal:derives G (Eq z (binary TLam A body))) (use:forall J f B a i b j,mv G J f ->
  derives J (Eq (rn f T) (pi (rn f A) B)) -> derives J (ArithmeticRankedLookupInterfaces.grades (rm f Q)
  (rn f n) (rn f D) (rn f A) B a i b j) -> derives J (rename_formula f goal)) : derives G goal.
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1);[|exact (and_right _ _ _ received)].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |- derives (?F::?L) _ => pose (more:=ArithmeticSourceModelWitnesses.under_block 1 G (normal_bound Q) F);
   pose (formation:=here L F) end.
 eapply (ArithmeticProductFormationRead.at_lambda _ (rm Datatypes.S Q) (rm Datatypes.S M) _ _ _ _ _ _ (Var 0) _
   ltac:(lift more mq conditions_rename) ltac:(lift more mm conditions_rename) ltac:(lift more into ArithmeticTypedSourceTransfer.includes_rename)
   formation ltac:(lift more (and_left _ _ _ received) ArithmeticFusedCompactVariableOrigin.typed_ren)).
 - pose proof(more _ literal)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - intros J f B a i b j later prod ranks;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   unfold up in prod,ranks;rewrite !rename_term_comp in prod;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in ranks.
   eapply (use J _ B a i b j (ArithmeticSourceStageSelection.compose _ _ _ _ _ more later) prod ranks).
Qed.

(** Determine the shifted product at the registered function, and use its
    literal domain to type the value on the right child's substitution row. *)
Theorem selected_declaration G X Z P w I U D V C oh th base p b (v o:nat->term)
 fn x result uf lf goal
 (Q:=ArithmeticSelectedStampWitness.obs X)(n:=v 0)(a:=ArithmeticDevelopedPhysicalQueryMotive.address n base)(E:=a 1)
 (grant:derives G (ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V C oh th))
 (law:derives G (ArithmeticDevelopedDeclarationPolicy.law X w V))
 (level:derives G (Eq n (w 3)))
 (machine:derives G (ArithmeticLiftedPassAgreementEffects.valid b))
 (step:derives G (ArithmeticLiftedPassCases.observations b ArithmeticLiftedPassProgram.Beta v))
 (original:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ n) E fn x result o))
 (left:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a fn (o 10) uf lf (pi (o 0) (o 1)) (o 9) (o 11)))
 (lt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) uf lf n (v 1) (v 3))
 (chosen:derives G (ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedSelectedQuerySource.box w) (a 3) fn))
 (use:forall J f B c i,mv G J f ->
  derives J (ty (rm f Q) (rn f n) (rn f D) (rn f (w 5)) (pi (rn f (v 7)) B)) ->
  derives J (wk (rn f (w 4)) (pi (rn f (v 7)) B) (pi (rn f (o 0)) (rn f (o 1)))) ->
  derives J (ArithmeticWorkerBodyLabelledLambda.sorted (rm f Q) (rn f n) (rn f D) (rn f (v 7)) c i) -> derives J (rename_formula f goal)) : derives G goal.
Proof.
 pose (mq:=and_left _ _ _ (and_right _ _ _ grant)).
 pose (op:=ArithmeticDevelopedEnclosingBodyQuery.at_registered_input G X Z P w I U D V C oh th a p v fn (o 10) uf lf (pi (o 0) (o 1)) (o 9) (o 11) grant left lt chosen level).
 pose (signed:=ArithmeticDevelopedSignedMarkedPass.at_operator G X Z b n D (v 1) V (v 3) (binary TLam (v 7) (v 11))
   (ArithmeticRankedRedexProgram.binder_stamp (v 14) (v 15) (v 16) (v 17)) mq (and_left _ _ _ machine) op (and_left _ _ _ step)).
 pose (anchor:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ left))).
 assert (grids:derives G (ArithmeticDevelopedSourceChecks.models X w)) by EAProofTactics.ProjectField.field grant.
 pose (copied:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ left)))).
 pose (same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected G (ArithmeticFusedSelectedQuerySource.box w) (a 3) (a 5) (w 6)
     fn (o 10) uf lf (and_right _ _ _ (and_right _ _ _ grids)) copied chosen).
 destruct (ArithmeticDevelopedRegisteredChildren.track_source _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ same) (and_right _ _ _ same) lt) as [[first last] route].
 assert (fund:derives G (ArithmeticFusedSelectedPathStart.funded X P w)) by EAProofTactics.ProjectField.field grant.
 pose (zero:=and_left _ _ _ (ArithmeticDevelopedRootCallee.returned G X P w (a 0) E (a 2) (a 3) (a 4) (a 5) (w 6)
    p n (v 1) (v 3) (and_left _ _ _ fund) anchor level first last route)).
 pose (whole:=ArithmeticDevelopedRegisteredDomain.whole G X P w (a 2) (a 0) E (a 3) (a 4) (a 5) fn x result o V mq
    (and_right _ _ _ (and_right _ _ _ grids)) law anchor original chosen zero).
 pose (source:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ grant)).
 eapply (ArithmeticFusedSelectedTypedMarkView.invert G X Z n D (binary TLam (v 7) (v 11)) V _ _ (and_left _ _ _ signed) (and_right _ _ _ signed)).
 intros J f rule s more dep env term0 ty0 label hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in term0.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact term0];discriminate].
 pose (ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ term0).
 assert (prod:derives J (Eq (rn f V) (pi (rn f (v 7)) (s 4)))).
 { eapply transitivity;[exact (transitivity _ _ _ _ ty0 (and_left _ _ _ (and_right _ _ _ hdr)))|].
   apply ArithmeticBinaryConstructors.binary_equal;[apply symmetry;exact ann|apply eq_reflexivity]. }
 pose (link:=ltac:(pose proof(more _ whole) as r;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in r;exact r):
   derives J (wk (rn f (w 4)) (rn f V) (pi (rn f (o 0)) (rn f (o 1))))).
 assert (updated:derives J (wk (rn f (w 4)) (pi (rn f (v 7)) (s 4)) (pi (rn f (o 0)) (rn f (o 1))))).
 { eapply ArithmeticDevelopedCertifiedShift.open_witness;[exact link|];intros L g W later shifted.
   rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
   eapply ArithmeticDevelopedCertifiedShift.record;[exact (and_left _ _ _ shifted)|].
   eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ shifted)];repeat first[split|exact tt|apply eq_reflexivity|exact (later _ prod)]. }
 pose (dom:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hdr))).
 assert (small:derives J (ty (rm f Q) (rn f n) (rn f D) (rn f (v 7)) (srt (s 3)))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ dom)];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;assumption]. }
 pose proof (more _ source) as rep;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in rep.
 eapply (use J f (s 4) (s 3) (s 5) more);[|exact updated|exact (and_intro _ _ _ small (and_right _ _ _ dom))].
 eapply ArithmeticFactTransport.transport;[|exact rep];repeat first[split|exact tt|apply eq_reflexivity|exact prod|apply symmetry;exact (more _ level)].
Qed.

Theorem selected_product G X Z P w I U D V C oh th K Y base F T R budget peak ctrl p b (v o:nat->term)
 fn x result uf lf goal
 (Q:=ArithmeticSelectedStampWitness.obs X)(n:=v 0)(a:=ArithmeticDevelopedPhysicalQueryMotive.address n base)(E:=a 1)
 (available:ArithmeticDevelopedPhysicalStructuralRules.budget G X Z P w I U D V C oh th K Y E F T R budget peak ctrl)
 (level:derives G (Eq n (w 3)))
 (machine:derives G (ArithmeticLiftedPassAgreementEffects.valid b))
 (step:derives G (ArithmeticLiftedPassCases.observations b ArithmeticLiftedPassProgram.Beta v))
 (original:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ n) E fn x result o))
 (left:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a fn (o 10) uf lf (pi (o 0) (o 1)) (o 9) (o 11)))
 (lt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) uf lf n (v 1) (v 3))
 (chosen:derives G (ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedSelectedQuerySource.box w) (a 3) fn))
 (use:forall J f B c,mv G J f ->
  derives J (ty (rm f Q) (rn f n) (rn f D) (rn f (w 5)) (pi (rn f (v 7)) B)) ->
  derives J (wk (rn f (w 4)) (pi (rn f (v 7)) B) (pi (rn f (o 0)) (rn f (o 1)))) ->
  derives J (ty (rm f Q) (rn f n) (rn f D) (rn f (v 7)) (srt c)) -> derives J (rename_formula f goal)) : derives G goal.
Proof.
 destruct available as [grant ready root decl rs paid scene0 my].
 eapply (selected_declaration G X Z P w I U D V C oh th base p b v o fn x result uf lf goal grant
   (ArithmeticDevelopedDeclarationPolicy.purchase _ _ _ _ ready root decl) level machine step original left lt chosen).
 intros J f B c i more rep link formed;exact (use J f B c more rep link (and_left _ _ _ formed)).
Qed.

Theorem at_hit G X Z P w I U D V C oh th K Y base F T R budget peak ctrl p b (v o:nat->term)
 fn x result uf lf raw script z
 (Q:=ArithmeticSelectedStampWitness.obs X)(n:=v 0)(a:=ArithmeticDevelopedPhysicalQueryMotive.address n base)(E:=a 1)
 (available:ArithmeticDevelopedPhysicalStructuralRules.budget G X Z P w I U D V C oh th K Y E F T R budget peak ctrl)
 (money:derives G (funds peak K))(level:derives G (Eq n (w 3)))
 (machine:derives G (ArithmeticLiftedPassAgreementEffects.valid b))
 (step:derives G (ArithmeticLiftedPassCases.observations b ArithmeticLiftedPassProgram.Beta v))
 (original:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ n) E fn x result o))
 (left:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a fn (o 10) uf lf (pi (o 0) (o 1)) (o 9) (o 11)))
 (lt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) uf lf n (v 1) (v 3))
 (chosen:derives G (ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedSelectedQuerySource.box w) (a 3) fn))
 (physical:derives G (row K n (w 4) (w 5) x raw script z)) : derives G (judgment Q (target F T R) n D z (v 7)).
Proof.
 eapply (selected_product G X Z P w I U D V C oh th K Y base F T R budget peak ctrl p b v o fn x result uf lf _
     available level machine step original left lt chosen).
 intros J f B c more rep updated small;rewrite judgment_ren.
 destruct available as [grant ready root decl rs paid scene0 my].
 pose (mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs)).
 pose (here0:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level) scene0).
 assert (cut:derives G (Le (w 4) n)) by (eapply ArithmeticOrderDeductions.right_equality;[exact (and_left _ _ _ (and_right _ _ _ here0))|apply ArithmeticDigitBounds.extend_left]).
 pose (nx:=ArithmeticFusedZeroHead.second G Q ArithmeticBinaryConstructors.AppNode (Succ n) fn x mq (and_left _ _ _ (and_left _ _ _ original))).
 pose proof (more _ original) as old;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in old.
 pose (parts:=and_left _ _ _ (and_right _ _ _ old)).
 eapply judgment_intro;[|exact small].
 eapply (shifted_operand J (rm f Q) (rm f K) (rf f F) (rn f T) (rn f R) (rn f budget) (rn f peak) (rr f ctrl)
   (rn f n) (rn f (w 4)) (rn f D) (rn f E) (rn f (w 5)) (rn f fn) (rn f x) (rn f (o 0)) (rn f (o 1))
   (rn f (v 7)) B (rn f (o 2)) (rn f (o 3)) (rn f raw) (rn f script) (rn f z)
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs)
   ltac:(lift more paid ArithmeticFusedOperandStamp.row_ren) ltac:(lift more here0 ArithmeticFusedOperandScene.scene_ren)
   ltac:(lift more money ArithmeticDevelopedCompactPackage.funded_ren) (more _ cut)).
 - exact rep.
 - EAProofTactics.ProjectField.field parts.
 - exact updated.
 - lift more nx ArithmeticHereditaryNormalSyntax.normal_rename.
 - EAProofTactics.ProjectField.field parts.
 - EAProofTactics.ProjectField.field parts.
 - EAProofTactics.ProjectField.field parts.
 - lift more physical ArithmeticCapturedBinderRows.row_ren.
Qed.
(** The right track and its earlier booked sweep construct the subject row
    internally, retaining the endpoint named by the supplied successor read. *)
Theorem at_read G X Z P w I U D V C oh th K Y base F T R budget peak ctrl p q b (v o:nat->term)
 fn x result uf lf ux lx e mid rem pass d g flag code z M O N H E0
 (Q:=ArithmeticSelectedStampWitness.obs X)(n:=v 0)(a:=ArithmeticDevelopedPhysicalQueryMotive.address n base)
 (E:=a 1)(src:=ArithmeticProjectedSweepWindow.source mid)(initial:=ArithmeticSourceLocations.at_model mid)
 (available:ArithmeticDevelopedPhysicalStructuralRules.budget G X Z P w I U D V C oh th K Y E F T R budget peak ctrl)
 (money:derives G (funds peak K))(level:derives G (Eq n (w 3)))
 (machine:derives G (ArithmeticLiftedPassAgreementEffects.valid b))(step:derives G (ArithmeticLiftedPassCases.observations b ArithmeticLiftedPassProgram.Beta v))
 (original:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ n) E fn x result o))
 (left:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a fn (o 10) uf lf (pi (o 0) (o 1)) (o 9) (o 11)))
 (lt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) uf lf n (v 1) (v 3))
 (chosen:derives G (ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedSelectedQuerySource.box w) (a 3) fn))
 (right:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a x (o 12) ux lx (o 0) (o 3) (o 13)))
 (rt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) ux lx n (v 2) (v 4))
 (instance:Q=ArithmeticTypedModelSyntax.instance (ArithmeticDevelopedClassifierTables.bill initial) O N H E0)
 (fits:derives G (ArithmeticFusedPathDeclarationSquarePrice.bounds initial src))
 (win:ArithmeticProjectedSweepWindow.paid G e mid (Succ rem) peak)
 (tables:derives G (ArithmeticParallelPassBounds.ready (ArithmeticProjectedSweepWindow.end_value peak) pass)) (time:derives G (Le d rem))
 (edge:derives G (ArithmeticParallelPassObservation.obs q n (v 2) (v 8)))
 (child:derives G (ArithmeticDevelopedBookedChart.booked p q d n (v 8) (v 10) g flag))
 (A Pol:ArithmeticRankedOccurrenceInduction.motive)(tree:derives G (ArithmeticFusedOccurrenceCopyTreeLive.good A p n (v 8) (v 10)))
 (past:derives G (ArithmeticDevelopedHistoryClock.line (ArithmeticFusedOccurrenceCopyPolicy.observed A Pol) p
     (ArithmeticParallelPassBounds.runs (ArithmeticProjectedSweepWindow.end_value peak)) (pass 4) d))
 (mm:derives G (conditions M))(known:derives G (ArithmeticTypedSourcePackets.read M n (v 8) code z)) :
 derives G (judgment Q (target F T R) n D z (v 7)).
Proof.
 destruct available as [grant ready root decl rs prior place my].
 pose (sc:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level) place).
 assert (cut:derives G (Le (w 4) n)) by (eapply ArithmeticOrderDeductions.right_equality;[exact (and_left _ _ _ (and_right _ _ _ sc))|apply ArithmeticDigitBounds.extend_left]).
 assert (size:derives G (Le (normal_bound Q) (ArithmeticTermTowerBounds.iterate 11 src))).
 { rewrite instance;exact (ArithmeticDevelopedClassifierCost.normal_bound G initial src (and_left _ _ _ fits) (and_right _ _ _ fits)). }
 eapply (ArithmeticDevelopedRegisteredInputRead.registered G K M A Pol p q e mid rem peak pass n X Z P w I U D V C oh th base
    x (o 0) (o 12) ux lx (o 3) (o 13) (v 2) (v 8) (v 4) d (v 10) g flag code z _
    grant level cut size right rt win tables time edge child tree past (ArithmeticFusedPathDeclarationProductRanks.compact rs) money mm known).
 intros J f script more row0;rewrite judgment_ren.
 eapply (at_hit J (ArithmeticSelectedStampWitness.ren f X) (rn f Z) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P) (rr f w)
   (rn f I) (rn f U) (rn f D) (rn f V) (rn f C) (rn f oh) (rn f th) (rm f K) (rm f Y) (rr f base) (rf f F) (rn f T) (rn f R)
   (rn f budget) (rn f peak) (rr f ctrl) (rr f p) (rr f b) (rr f v) (rr f o) (rn f fn) (rn f x) (rn f result)
   (rn f uf) (rn f lf) (rn f (v 2)) script (rn f z)).
 - constructor.
   + lift more grant ArithmeticDevelopedFiringDecrease.facts_ren.
   + lift more ready ArithmeticSelectedStampLeaves.ready_ren.
   + exact (more _ root).
   + lift more decl ArithmeticDevelopedDeclarationLink.declared_ren.
   + exact (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs).
   + lift more prior ArithmeticFusedOperandStamp.row_ren.
   + lift more place ArithmeticFusedOperandScene.scene_ren.
   + lift more my ArithmeticTypedSourceTransfer.models_rename.
 - lift more money ArithmeticDevelopedCompactPackage.funded_ren.
 - exact (more _ level).
 - lift more machine ArithmeticLiftedPassAgreementEffects.valid_ren.
 - lift more step ArithmeticLiftedPassFunctionality.observations_ren.
 - lift more original ArithmeticOriginalApplicationOccurrences.origin_ren.
 - pose proof (more _ left) as node;unfold a in node;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren,ArithmeticBinaryConstructors.binary_rename in node;exact node.
 - exact (ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ more lt).
 - lift more chosen ArithmeticFusedOccurrenceCopyChoice.picked_ren.
 - exact row0.
Qed.
End ArithmeticDevelopedRegisteredInputTyping.
Print Assumptions ArithmeticDevelopedRegisteredInputTyping.shifted_operand.
Print Assumptions ArithmeticDevelopedRegisteredInputTyping.at_hit.
Print Assumptions ArithmeticDevelopedRegisteredInputTyping.at_read.
Print Assumptions ArithmeticDevelopedRegisteredInputTyping.lambda_grades.
Print Assumptions ArithmeticDevelopedRegisteredInputTyping.selected_product.
Print Assumptions ArithmeticDevelopedRegisteredInputTyping.selected_declaration.
