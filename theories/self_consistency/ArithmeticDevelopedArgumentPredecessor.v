(** Type the recorded argument at a selected application by descent on the
    original argument code. The signed callee supplies the formation of the
    replacement domain, including its numeral in the original observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticOrderDeductions
 ArithmeticBinaryConstructors ArithmeticFusedOperandQuery ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer
 ArithmeticTypingRowDescent ArithmeticWorkerBodyLabelledLambda ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticNormalizedProgram ArithmeticFusedCompactVariableOrigin ArithmeticSelectedStampWitness ArithmeticDevelopedPhysicalQueryMotive
 ArithmeticDevelopedRegisteredInputTyping ArithmeticDevelopedEnclosingCutoffRead ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedDeclarationPolicy ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassCases ArithmeticLiftedPassProgram
 ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedRegisteredChildren ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource
 ArithmeticDevelopedCompactPackage ArithmeticDevelopedCertifiedShift ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticSourceModelWitnesses ArithmeticFusedZeroHead ArithmeticDigitBounds ArithmeticArgumentPruning ArithmeticProductFormationRead
 ArithmeticRankedLookupInterfaces ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax
 ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedRegisteredInputRead ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedFiringDecrease
 ArithmeticLiftedPassFunctionality ArithmeticOffsetSubstitutionSetup ArithmeticProjectedSweepWindow ArithmeticParallelPassBounds
 ArithmeticDevelopedBookedChart ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyTreeLive ArithmeticDevelopedHistoryClock
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticTypedSourcePackets ArithmeticTermTowerBounds ArithmeticNormalizedApplicationOrigin.
Module ArithmeticDevelopedArgumentPredecessor.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.TransportLift.
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation resources := ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene := ArithmeticFusedOperandScene.scene.
Local Abbreviation prior := ArithmeticFusedOperandQuery.prior.
Local Abbreviation dst := ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sorted := ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters.
Local Abbreviation pi := (binary TPi). Local Abbreviation app := (binary TApp).
Local Abbreviation fund := ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation wk := ArithmeticDevelopedCertifiedShift.witnessed.

Lemma at_rows G Q K F T R budget peak ctrl n k E D u fn x W raw script z rawW scriptW A c i
 (M:=dst F T R) (bank:resources G Q K M F T R budget peak ctrl)
 (smaller:derives G (prior Q K M F peak ctrl (app fn x)))
 (place:derives G (scene Q F peak ctrl n k E D u))
 (operand:derives G (ty Q (Succ n) E x W)) (normal:derives G (nf Q (Succ n) x))
 (subject_row:derives G (row K n k u x raw script z))
 (domain_row:derives G (row K n k u W rawW scriptW A)) (domain:derives G (sorted Q n D A c i)) :
 derives G (typed M n D z A).
Proof.
 pose (clock:=ArithmeticTypingRowDescent.carrier Q).
 pose (slots:=ArithmeticFusedOperandQuery.slots clock n k E D u W raw script z rawW scriptW A c i).
 pose (into:=ArithmeticFusedPathDeclarationProductRanks.incl bank).
 pose (mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready bank)).
 apply and_intro.
 - apply (ArithmeticFusedOperandQuery.lower G Q K M F T R budget peak ctrl (app fn x) x slots bank smaller
           (ArithmeticBinaryConstructors.second_bound G TApp fn x)).
   apply and_intro;[exact place|]. apply and_intro;[apply ArithmeticOrderDeductions.reflexive|].
   apply and_intro.
   + apply and_intro;[apply and_intro;[exact operand|]|exact (ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq operand)].
     exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal [Succ n;x] into normal).
   + apply and_intro;[exact subject_row|]. apply and_intro;[exact domain_row|]. apply and_intro.
     * exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing [n;D;A;unary TSort c] into (and_left _ _ _ domain)).
     * exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural [c;i] into (and_right _ _ _ domain)).
 - exact (ArithmeticFusedPathDeclarationSortRanks.normal G K M peak n k u x raw script z
     (ArithmeticFusedPathDeclarationProductRanks.compact bank) (ArithmeticFusedPathDeclarationProductRanks.normal bank)
     (ArithmeticFusedPathDeclarationProductRanks.ksize bank) (ArithmeticFusedPathDeclarationProductRanks.paid bank) subject_row).
Qed.

Lemma at_product G Q K F T R budget peak ctrl n k E D u fn x W C A B code raw script z c i
 (M:=dst F T R) (bank:resources G Q K M F T R budget peak ctrl)
 (smaller:derives G (prior Q K M F peak ctrl (app fn x))) (place:derives G (scene Q F peak ctrl n k E D u))
 (cash:derives G (fund peak K)) (cut:derives G (Le k n))
 (replace:derives G (ty Q n D u (pi A B))) (caller:derives G (ty Q (Succ n) E fn (pi W C)))
 (link:derives G (wk k (pi A B) (pi W C))) (formation:derives G (ty Q (Succ n) E W (unary TSort code)))
 (operand:derives G (ty Q (Succ n) E x W)) (normal:derives G (nf Q (Succ n) x))
 (subject_row:derives G (row K n k u x raw script z)) (domain:derives G (sorted Q n D A c i)) :
 derives G (typed M n D z A).
Proof.
 eapply (ArithmeticDevelopedEnclosingCutoffRead.purchased G Q K peak n k D E u fn W C A B code _
   (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready bank)) (ArithmeticFusedPathDeclarationProductRanks.compact bank)
   (and_right _ _ _ (ArithmeticFusedPathDeclarationProductRanks.qsize bank)) cash replace caller formation cut link).
 intros J f h more readW; rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose proof (more _ smaller) as prefix; rewrite ArithmeticFusedOperandQuery.prior_ren,ArithmeticBinaryConstructors.binary_rename in prefix.
 eapply (at_rows J (rm f Q) (rm f K) (ArithmeticTypingOffsetParameters.rename_parameters f F) (rn f T) (rn f R)
   (rn f budget) (rn f peak) (ArithmeticParallelPassObservation.ren f ctrl) (rn f n) (rn f k) (rn f E) (rn f D)
   (rn f u) (rn f fn) (rn f x) (rn f W) (rn f raw) (rn f script) (rn f z) (rn f A) h (rn f A) (rn f c) (rn f i)
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more bank) prefix).
 - lift more place ArithmeticFusedOperandScene.scene_ren.
 - lift more operand ArithmeticTypedEnvironmentSyntax.typing_rename.
 - lift more normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift more subject_row ArithmeticCapturedBinderRows.row_ren.
 - exact readW.
 - lift more domain ArithmeticWorkerBodyLabelledLambda.sorted_rename.
Qed.

Theorem at_hit G X Z P w I U D V C oh th K base F T R budget peak ctrl p b (v o:nat->term)
 fn x result uf lf raw script z
 (Q:=ArithmeticSelectedStampWitness.obs X)(n:=v 0)(a:=ArithmeticDevelopedPhysicalQueryMotive.address n base)(E:=a 1)
 (M:=dst F T R)
 (grant:derives G (ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V C oh th))
 (law:derives G (ArithmeticDevelopedDeclarationPolicy.law X w V))
 (bank:resources G Q K M F T R budget peak ctrl)
 (prefix:derives G (prior Q K M F peak ctrl (app fn x)))
 (place:derives G (scene Q F peak ctrl n (w 4) E D (w 5)))
 (money:derives G (fund peak K))(level:derives G (Eq n (w 3)))
 (machine:derives G (ArithmeticLiftedPassAgreementEffects.valid b))
 (step:derives G (ArithmeticLiftedPassCases.observations b ArithmeticLiftedPassProgram.Beta v))
 (original:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ n) E fn x result o))
 (left:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a fn (o 10) uf lf (pi (o 0) (o 1)) (o 9) (o 11)))
 (lt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) uf lf n (v 1) (v 3))
 (chosen:derives G (ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedSelectedQuerySource.box w) (a 3) fn))
 (physical:derives G (row K n (w 4) (w 5) x raw script z)) : derives G (ArithmeticDevelopedRegisteredInputTyping.judgment Q M n D z (v 7)).
Proof.
 eapply (ArithmeticDevelopedRegisteredInputTyping.selected_declaration G X Z P w I U D V C oh th base p b v o fn x result uf lf _
    grant law level machine step original left lt chosen).
 intros J f B c i more rep link domain;rewrite ArithmeticDevelopedRegisteredInputTyping.judgment_ren.
 apply (ArithmeticDevelopedRegisteredInputTyping.judgment_intro _ _ _ _ _ _ _ (unary TSort c));[|exact (and_left _ _ _ domain)].
 pose (mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready bank)).
 pose (nx:=ArithmeticFusedZeroHead.second G Q ArithmeticBinaryConstructors.AppNode (Succ n) fn x mq (and_left _ _ _ (and_left _ _ _ original))).
 assert (cut:derives G (Le (w 4) n)) by (eapply ArithmeticOrderDeductions.right_equality;[exact (and_left _ _ _ (and_right _ _ _ place))|apply ArithmeticDigitBounds.extend_left]).
 pose proof (more _ original) as old;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in old.
 pose (parts:=and_left _ _ _ (and_right _ _ _ old)).
 pose proof (more _ prefix) as smaller;rewrite ArithmeticFusedOperandQuery.prior_ren,ArithmeticBinaryConstructors.binary_rename in smaller.
 eapply (at_product J (rm f Q) (rm f K) (ArithmeticTypingOffsetParameters.rename_parameters f F) (rn f T) (rn f R)
   (rn f budget) (rn f peak) (ArithmeticParallelPassObservation.ren f ctrl) (rn f n) (rn f (w 4)) (rn f E) (rn f D)
   (rn f (w 5)) (rn f fn) (rn f x) (rn f (o 0)) (rn f (o 1)) (rn f (v 7)) B (rn f (o 2))
   (rn f raw) (rn f script) (rn f z) c i
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more bank) smaller).
 - lift more place ArithmeticFusedOperandScene.scene_ren.
 - lift more money ArithmeticDevelopedCompactPackage.funded_ren.
 - exact (more _ cut).
 - exact rep.
 - EAProofTactics.ProjectField.field parts.
 - exact link.
 - EAProofTactics.ProjectField.field parts.
 - EAProofTactics.ProjectField.field parts.
 - lift more nx ArithmeticHereditaryNormalSyntax.normal_rename.
 - lift more physical ArithmeticCapturedBinderRows.row_ren.
 - exact domain.
Qed.

Theorem at_read G X Z P w I U D V C oh th K base F T R budget peak ctrl p q b (v o:nat->term)
 fn x result uf lf ux lx e mid rem pass d g flag code z Y
 (Q:=ArithmeticSelectedStampWitness.obs X)(n:=v 0)(a:=ArithmeticDevelopedPhysicalQueryMotive.address n base)
 (E:=a 1)(M:=dst F T R)
 (grant:derives G (ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V C oh th))
 (law:derives G (ArithmeticDevelopedDeclarationPolicy.law X w V))
 (bank:resources G Q K M F T R budget peak ctrl)
 (prefix:derives G (prior Q K M F peak ctrl (app fn x))) (place:derives G (scene Q F peak ctrl n (w 4) E D (w 5)))
 (money:derives G (fund peak K))(level:derives G (Eq n (w 3)))
 (machine:derives G (ArithmeticLiftedPassAgreementEffects.valid b))(step:derives G (ArithmeticLiftedPassCases.observations b ArithmeticLiftedPassProgram.Beta v))
 (original:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ n) E fn x result o))
 (left:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a fn (o 10) uf lf (pi (o 0) (o 1)) (o 9) (o 11)))
 (lt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) uf lf n (v 1) (v 3))
 (chosen:derives G (ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedSelectedQuerySource.box w) (a 3) fn))
 (right:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a x (o 12) ux lx (o 0) (o 3) (o 13)))
 (rt:ArithmeticDevelopedRegisteredChildren.track G p (a 4) ux lx n (v 2) (v 4))
 (size:derives G (Le (normal_bound Q) (ArithmeticTermTowerBounds.iterate 11 (ArithmeticProjectedSweepWindow.source mid))))
 (win:ArithmeticProjectedSweepWindow.paid G e mid (Succ rem) peak)
 (tables:derives G (ArithmeticParallelPassBounds.ready (ArithmeticProjectedSweepWindow.end_value peak) pass)) (time:derives G (Le d rem))
 (edge:derives G (ArithmeticParallelPassObservation.obs q n (v 2) (v 8)))
 (child:derives G (ArithmeticDevelopedBookedChart.booked p q d n (v 8) (v 10) g flag))
 (A Pol:ArithmeticRankedOccurrenceInduction.motive)(tree:derives G (ArithmeticFusedOccurrenceCopyTreeLive.good A p n (v 8) (v 10)))
 (past:derives G (ArithmeticDevelopedHistoryClock.line (ArithmeticFusedOccurrenceCopyPolicy.observed A Pol) p
     (ArithmeticParallelPassBounds.runs (ArithmeticProjectedSweepWindow.end_value peak)) (pass 4) d))
 (mm:derives G (conditions Y))(known:derives G (ArithmeticTypedSourcePackets.read Y n (v 8) code z)) :
 derives G (ArithmeticDevelopedRegisteredInputTyping.judgment Q M n D z (v 7)).
Proof.
 assert (cut:derives G (Le (w 4) n)) by (eapply ArithmeticOrderDeductions.right_equality;[exact (and_left _ _ _ (and_right _ _ _ place))|apply ArithmeticDigitBounds.extend_left]).
 eapply (ArithmeticDevelopedRegisteredInputRead.registered G K Y A Pol p q e mid rem peak pass n X Z P w I U D V C oh th base
   x (o 0) (o 12) ux lx (o 3) (o 13) (v 2) (v 8) (v 4) d (v 10) g flag code z _
   grant level cut size right rt win tables time edge child tree past (ArithmeticFusedPathDeclarationProductRanks.compact bank) money mm known).
 intros J f script more row0;rewrite ArithmeticDevelopedRegisteredInputTyping.judgment_ren.
 pose proof (more _ prefix) as smaller;rewrite ArithmeticFusedOperandQuery.prior_ren,ArithmeticBinaryConstructors.binary_rename in smaller.
 eapply (at_hit J (ArithmeticSelectedStampWitness.ren f X) (rn f Z) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P)
   (ArithmeticParallelPassObservation.ren f w) (rn f I) (rn f U) (rn f D) (rn f V) (rn f C) (rn f oh) (rn f th)
   (rm f K) (ArithmeticParallelPassObservation.ren f base) (ArithmeticTypingOffsetParameters.rename_parameters f F) (rn f T) (rn f R)
   (rn f budget) (rn f peak) (ArithmeticParallelPassObservation.ren f ctrl) (ArithmeticParallelPassObservation.ren f p)
   (ArithmeticParallelPassObservation.ren f b) (ArithmeticParallelPassObservation.ren f v) (ArithmeticParallelPassObservation.ren f o)
   (rn f fn) (rn f x) (rn f result) (rn f uf) (rn f lf) (rn f (v 2)) script (rn f z)).
 - lift more grant ArithmeticDevelopedFiringDecrease.facts_ren.
 - lift more law ArithmeticDevelopedDeclarationPolicy.law_ren.
 - exact (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more bank).
 - exact smaller.
 - lift more place ArithmeticFusedOperandScene.scene_ren.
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
End ArithmeticDevelopedArgumentPredecessor.
Print Assumptions ArithmeticDevelopedArgumentPredecessor.at_rows.
Print Assumptions ArithmeticDevelopedArgumentPredecessor.at_product.
Print Assumptions ArithmeticDevelopedArgumentPredecessor.at_hit.
Print Assumptions ArithmeticDevelopedArgumentPredecessor.at_read.
