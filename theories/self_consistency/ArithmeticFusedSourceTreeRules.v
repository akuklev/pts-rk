(** The original source endpoints for jointly application-free body and classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourceTransfer ArithmeticFactTransport
 ArithmeticBinderSkeletonCertified ArithmeticFusedSourceTreeFormation ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticSelectedCodomainLeaves ArithmeticBetaProductTyping ArithmeticSourceTypedEndpoint
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticSourceBinderOffsets
 ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticSourceApplicationObservations ArithmeticFusedOuterSourceRules ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceParallelContractum
 ArithmeticSourceApplicationSelection ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticFusedSourceTreeEntry ArithmeticFusedHigherRankTwoSourceRoom ArithmeticCapturedLiteralEntry ArithmeticFusedRetainedCalleeInputs ArithmeticSourceBetaLambda ArithmeticFusedPathDeclarationTreeApplication.
Module ArithmeticFusedSourceTreeRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation budget:=ArithmeticFusedPathDeclarationAllocation.budget. Local Abbreviation input:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation endpoint:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation at0:=ArithmeticSourceLocations.at_model.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation subject:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation target:=ArithmeticSourceApplicationSelection.target.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Definition pair Q t C:=And(pure(normal_bound Q)t)(pure(normal_bound Q)C).
Lemma pair_ren Q t C f:rename_formula f(pair Q t C)=pair(rename_parameters f Q)(rn f t)(rn f C).
Proof. unfold pair;cbn[rename_formula];rewrite !ArithmeticBinderSkeletonCertified.pure_rename;reflexivity. Qed.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.

Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (tree:derives G(pair(at0 w)(wt 7)(wc 7))):derives G(endpoint(at0 b)(p 2)(p 3)u z(p 13)).
Proof.
 pose(rs:=ArithmeticFusedPathDeclarationAllocation.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(big:=ArithmeticFusedHigherRankTwoSourceRoom.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(arg:=ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(num:=ArithmeticSourceBetaLambda.numeric _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct obs as [[tr oo bg rr0 da dc dt dx] guard dig fr0 su co]. pose(mq:=and_left _ _ _ rs).
 pose(class0:=ArithmeticTypedSourceBetaFrame.at_sort G(at0 w)(Succ(p 2))(xt(p 3)(wa 7))(p 7)(p 13)wc mq dc).
 pose(body0:=ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq dt class0).
 pose(s:=slots(p 2)(p 3)(wx 7)(wa 7)(wc 7)u z(p 11)(p 12)(p 13)(p 14)).
 pose(mf:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr0).
 apply(ArithmeticFusedSourceTreeEntry.at_source G(at0 w)(at0 b)v s(wt 7)(shared v q)(shared v q)(p 12)j h rs big);
 [|exact tree|exact mf|exact mf|exact(and_right _ _ _ su)|exact(and_right _ _ _ co)].
 unfold ArithmeticFusedRetainedCalleeInputs.declarations;cbn[s slots ArithmeticCapturedLiteralEntry.slots nth].
 apply and_intro;[exact arg|apply and_intro;[apply and_intro;[eapply ArithmeticTypedSourceImages.typed|eapply ArithmeticTypedSourceImages.normal_value];exact body0|]].
 apply and_intro;[apply and_intro;[eapply ArithmeticTypedSourceImages.typed|eapply ArithmeticTypedSourceImages.normal_value];exact class0|exact num].
Qed.

Theorem application G b e mid stop r d h C p w s mode v q j k u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (tree:derives G(pair(at0 mid)(subject mode w)(w 11))):derives G(target mode(at0 stop)p w u z).
Proof.
 pose(rs:=ArithmeticFusedPathDeclarationAllocation.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(big:=ArithmeticFusedHigherRankTwoSourceRoom.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(arg:=ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(work:=ArithmeticFusedOuterSourceRules.application_work _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct obs as [src data digit fr0 su co]. pose(mf:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr0).
 destruct mode as [kind|].
 - eapply(ArithmeticFusedSourceTreeFormation.endpoint G(at0 mid)(at0 stop)v(p 0)(p 1)(w 2)(w 10)(w 14)(w 15)(w 11)(w 16)(shared v q)k(w 15)z rs arg);
   [apply and_intro;field(and_left _ _ _ work)|exact(and_right _ _ _ tree)|exact mf|exact(and_right _ _ _ co)].
 - pose(a:=slots(p 0)(p 1)(w 2)(w 10)(w 11)u z(w 14)(w 15)(w 16)(w 17)).
   eapply(ArithmeticFusedSourceTreeEntry.at_source G(at0 mid)(at0 stop)v a(w 1)(shared v q)(shared v q)(w 15)j k rs big);
   [|exact tree|exact mf|exact mf|exact(and_right _ _ _ su)|exact(and_right _ _ _ co)].
   unfold ArithmeticFusedRetainedCalleeInputs.declarations;cbn[a slots ArithmeticCapturedLiteralEntry.slots nth].
   apply and_intro;[exact arg|apply and_intro;[apply and_intro;field work|apply and_intro;[exact(and_left _ _ _ work)|]]].
   pose(children:=and_left _ _ _ data);do 4 apply and_right in children;eapply and_left;eapply and_right;exact children.
Qed.

Lemma when_pair G Q t C Z (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->
 derives J(pair(rename_parameters f Q)(rn f t)(rn f C))->derives J(rename_formula f Z)):derives G(Imp(pair Q t C)Z).
Proof.
 apply imp_intro;pose(tr:=here G(pair Q t C)).
 eapply(ArithmeticFusedPathDeclarationTreeApplication.choose _ (normal_bound Q)t C Z(and_left _ _ _ tr)(and_right _ _ _ tr)).
 intros J f X m _ _ _;apply(go J f);[intros A d;apply m,under;exact d|lift m tr pair_ren].
Qed.
Theorem beta_when G e a b c r d i k w p wa wc wt wx v q j h u z
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z):
 derives G(Imp(pair(at0 w)(wt 7)(wc 7))(endpoint(at0 b)(p 2)(p 3)u z(p 13))).
Proof.
 apply when_pair;intros J f m tree;rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticSourceLocations.at_model_rename.
 rewrite ArithmeticSourceLocations.at_model_rename in tree.
 exact(beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m obs)tree).
Qed.

Theorem application_when G b e mid stop r d h C p w s mode v q j k u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z):
 derives G(Imp(pair(at0 mid)(subject mode w)(w 11))(target mode(at0 stop)p w u z)).
Proof.
 apply when_pair;intros J f m tree;rewrite ArithmeticSourceApplicationObservations.target_ren,ArithmeticSourceLocations.at_model_rename.
 rewrite ArithmeticSourceLocations.at_model_rename,ArithmeticSourceApplicationSelection.sub_ren in tree.
 eapply application;[exact(ArithmeticSourceApplicationObservations.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m obs)|exact tree].
Qed.
End ArithmeticFusedSourceTreeRules.
Print Assumptions ArithmeticFusedSourceTreeRules.beta.
Print Assumptions ArithmeticFusedSourceTreeRules.application.
