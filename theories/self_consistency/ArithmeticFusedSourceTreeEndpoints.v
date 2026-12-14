(** Discharge both original source endpoints for a product of arbitrary
    application-free components. The original sort of its codomain is
    observed independently, including in the congruence projection. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourceTransfer ArithmeticFactTransport
 ArithmeticBinderSkeletonCertified ArithmeticFusedSourceTreeFormation ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticSelectedCodomainLeaves ArithmeticBetaProductTyping ArithmeticSourceTypedEndpoint
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticSourceBinderOffsets
 ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticSourceApplicationObservations ArithmeticFusedOuterSourceRules ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceParallelContractum
 ArithmeticSourceApplicationSelection ArithmeticDomainSyntax ArithmeticSourceStageSelection.
Module ArithmeticFusedSourceTreeEndpoints.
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

Definition product_tree Q t:=And(ArithmeticFusedPathDeclarationRecoveredProduct.is_product t)(pure(normal_bound Q)t).
Lemma product_tree_ren Q t f:rename_formula f(product_tree Q t)=product_tree(rename_parameters f Q)(rn f t).
Proof. unfold product_tree;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren,ArithmeticBinderSkeletonCertified.pure_rename;reflexivity. Qed.

Lemma reenter G Q Z v n D u A g i t C c p L J j y z
 (rs:derives G(budget Q Z v))(start:derives G(input Q n D u A g i))(orig:derives G(typed Q(Succ n)(xt D A)t C))
 (cls:derives G(ty Q(Succ n)(xt D A)C(srt c)))(tree:derives G(product_tree Q t))
 (mf:derives G(frame p))(body:derives G(next p n t u L j y))(cod:derives G(next p n C u J j z)):derives G(endpoint Z n D y z c).
Proof.
 pose(mq:=and_left _ _ _ rs). pose(mz:=and_left _ _ _ (and_right _ _ _ rs)).
 pose(bounds:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rs))).
 pose(dest:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rs))).
 assert(incl:derives G(inc Q Z)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mq|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mz|]].
   apply and_intro;eapply transitive with(t:=iterate 3590 v);[eapply transitive;[exact(and_left _ _ _ bounds)|apply increasing]|field dest|
   eapply transitive;[exact(and_right _ _ _ bounds)|apply increasing]|field dest]. }
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G t _ (and_left _ _ _ tree)).
 intros K f U V m shp.
 pose(Q1:=rename_parameters f Q). pose(Z1:=rename_parameters f Z).
 pose proof(m _ orig)as old;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename in old.
 assert(pr:derives K(ty Q1(Succ(rn f n))(xt(rn f D)(rn f A))(pi U V)(rn f C)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old)];eqs).
 eapply(ArithmeticBetaProductTyping.sort K Q1(Succ(rn f n))(xt(rn f D)(rn f A))U V(rn f C)_ ltac:(lift m mq conditions_rename)pr).
 intros H h a ai more eq0 num;rewrite ArithmeticDomainSyntax.ArithmeticDomainSyntax.rename_formula_comp,ArithmeticSourceTypedEndpoint.typed_ren.
 pose(full:=fun i0=>h(f i0)). pose(both:=ArithmeticSourceStageSelection.ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 rewrite rename_term_comp in eq0.
 pose proof(both _ orig)as ot;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename in ot.
 assert(sorted:derives H(typed(rename_parameters full Q)(Succ(rn full n))(xt(rn full D)(rn full A))(rn full t)(srt a))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ ot)];eqs|exact(and_right _ _ _ ot)]. }
 pose(st:=ltac:(lift both start ArithmeticSourceBinderOffsets.input_ren):derives H(input(rename_parameters full Q)(rn full n)(rn full D)(rn full u)(rn full A)(rn full g)(rn full i))).
 pose(fr:=ltac:(lift both mf ArithmeticParallelPassObservation.frame_rename):derives H(frame(rr full p))).
 pose(ret:=ArithmeticFusedSourceTreeFormation.endpoint H(rename_parameters full Q)(rename_parameters full Z)(rn full v)(rn full n)(rn full D)(rn full u)(rn full A)(rn full g)(rn full i)
 (rn full t)a(rr full p)(rn full L)(rn full j)(rn full y)ltac:(lift both rs ArithmeticFusedPathDeclarationAllocation.budget_ren)st sorted
 ltac:(lift both (and_right _ _ _ tree) ArithmeticBinderSkeletonCertified.pure_rename)fr ltac:(lift both body ArithmeticTypedSourceParallelContractum.next_rename)).
 pose proof(both _ cls)as tc;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in tc.
 pose proof(both _ dest)as limit;cbn[rename_formula]in limit;rewrite iterate_rename in limit.
 pose(sm:=height_monotone 256 3590 ltac:(lia)H(rn full v)).
 pose(seal:=ArithmeticSelectedCodomainLeaves.sort_value H(rename_parameters full Q)(rename_parameters full Z)(rr full p)(rn full v)(rn full n)(rn full D)(rn full A)(rn full C)(rn full u)(rn full c)a(rn full J)(rn full j)(rn full z)
 ltac:(lift both mq conditions_rename)ltac:(lift both mz conditions_rename)ltac:(lift both incl ArithmeticTypedSourceTransfer.includes_rename)fr(both _ (and_right _ _ _ bounds))
 (transitive _ _ _ _ sm(and_left _ _ _ limit))(transitive _ _ _ _ sm(and_right _ _ _ limit))tc(and_left _ _ _ (and_left _ _ _ st))eq0 ltac:(lift both cod ArithmeticTypedSourceParallelContractum.next_rename)).
 pose(back:=symmetry _ _ _ (and_left _ _ _ seal)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ ret)];eqs|apply and_intro;[exact(and_right _ _ _ ret)|exact(and_right _ _ _ seal)]].
Qed.

Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (tree:derives G(product_tree(at0 w)(wt 7))):derives G(endpoint(at0 b)(p 2)(p 3)u z(p 13)).
Proof.
 pose(rs:=ArithmeticFusedPathDeclarationAllocation.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(arg:=ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(mp:=and_left _ _ _ rs).
 destruct obs as [[tr oo bg rr0 da dc dt dx] guard dig fr0 su co].
 pose(class0:=ArithmeticTypedSourceBetaFrame.at_sort G(at0 w)(Succ(p 2))(xt(p 3)(wa 7))(p 7)(p 13)wc mp dc).
 pose(body0:=ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mp dt class0).
 eapply(reenter G(at0 w)(at0 b)v(p 2)(p 3)(wx 7)(wa 7)(p 11)(p 12)(wt 7)(wc 7)(p 13)(shared v q)j h(p 12)u z rs arg).
 - apply and_intro;[eapply ArithmeticTypedSourceImages.typed|eapply ArithmeticTypedSourceImages.normal_value];exact body0.
 - eapply ArithmeticTypedSourceImages.typed;exact class0.
 - exact tree.
 - exact(ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr0).
 - exact(and_right _ _ _ su).
 - exact(and_right _ _ _ co).
Qed.

Theorem application G b e mid stop r d h C p w s mode v q j k u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (tree:derives G(product_tree(at0 mid)(subject mode w))):derives G(target mode(at0 stop)p w u z).
Proof.
 pose(rs:=ArithmeticFusedPathDeclarationAllocation.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(arg:=ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(rows:=ArithmeticFusedOuterSourceRules.application_work _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct obs as [src data digit fr0 su co]. pose(mf:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr0).
 destruct mode as [kind|].
 - eapply(ArithmeticFusedSourceTreeFormation.endpoint G(at0 mid)(at0 stop)v(p 0)(p 1)(w 2)(w 10)(w 14)(w 15)(w 11)(w 16)(shared v q)k(w 15)z rs arg);
   [apply and_intro;field(and_left _ _ _ rows)|exact(and_right _ _ _ tree)|exact mf|exact(and_right _ _ _ co)].
 - eapply(reenter G(at0 mid)(at0 stop)v(p 0)(p 1)(w 2)(w 10)(w 14)(w 15)(w 1)(w 11)(w 16)(shared v q)j k(w 15)u z rs arg);
   [apply and_intro;field rows|field(and_left _ _ _ rows)|exact tree|exact mf|exact(and_right _ _ _ su)|exact(and_right _ _ _ co)].
Qed.

Lemma when_tree G Q t Z (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->
 derives J(product_tree(rename_parameters f Q)(rn f t))->derives J(rename_formula f Z)):
 derives G(Imp(product_tree Q t)Z).
Proof.
 apply imp_intro;pose(tr:=here G(product_tree Q t)).
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 _ t Z(and_left _ _ _ tr)).
 intros J f U V m _;apply(go J f);[intros W d;apply m,under;exact d|lift m tr product_tree_ren].
Qed.

Theorem beta_when G e a b c r d i k w p wa wc wt wx v q j h u z
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z):
 derives G(Imp(product_tree(at0 w)(wt 7))(endpoint(at0 b)(p 2)(p 3)u z(p 13))).
Proof.
 apply when_tree;intros J f m tree;rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticSourceLocations.at_model_rename.
 rewrite ArithmeticSourceLocations.at_model_rename in tree.
 exact(beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m obs)tree).
Qed.

Theorem application_when G b e mid stop r d h C p w s mode v q j k u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z):
 derives G(Imp(product_tree(at0 mid)(subject mode w))(target mode(at0 stop)p w u z)).
Proof.
 apply when_tree;intros J f m tree;rewrite ArithmeticSourceApplicationObservations.target_ren,ArithmeticSourceLocations.at_model_rename.
 rewrite ArithmeticSourceLocations.at_model_rename,ArithmeticSourceApplicationSelection.sub_ren in tree.
 eapply application;[exact(ArithmeticSourceApplicationObservations.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m obs)|exact tree].
Qed.
End ArithmeticFusedSourceTreeEndpoints.
Print Assumptions ArithmeticFusedSourceTreeEndpoints.beta.
Print Assumptions ArithmeticFusedSourceTreeEndpoints.application.
