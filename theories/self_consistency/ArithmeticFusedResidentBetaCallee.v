(** A physical beta row at a retained application identifies the substituted
    declaration. Its actual abstraction and body have the two grades of the
    original application. Its domain grade is below the root grade. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedResidentSelectedGrades ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticProjectedBinderOffsets
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin ArithmeticFusedSortGradeInduction ArithmeticRankedLookupInterfaces ArithmeticRankStampNodes
 ArithmeticTypedSourceTransfer ArithmeticTypingOffsetSetup ArithmeticCapturedBetaEndpoint ArithmeticFusedFutureTypedBinder ArithmeticSourceStageSelection ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticParallelPassObservation
 ArithmeticSourceModelWitnesses ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCapturedSelectedHead ArithmeticFusedPathDeclarationVariableRank
 ArithmeticFusedReadFiringGrades ArithmeticFusedBinderOperatorOrigin ArithmeticCapturedInnerReadCases ArithmeticFusedPathDeclarationApplicationSource ArithmeticJointBetaInputs
 ArithmeticTypingRowDescent ArithmeticTypingOffsetParameters ArithmeticSelectedDeclarationTransport ArithmeticTypedProductGrades ArithmeticNormalizedProgram.
Module ArithmeticFusedResidentBetaCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation get Q C k X:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;X]).
Local Abbreviation raw Q k u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;x]).
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation bounds:=ArithmeticTypedProductGrades.bounds. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Definition callee M n D ann b ca av cb bv:=ArithmeticBoundedQuantifierBlocks.exists_block 1(normal_bound M)
 (cert(up_parameters 1 M)(up 1 n)(up 1 D)(up 1 ann)(up 1 b)(Var 0)(up 1 ca)(up 1 av)(up 1 cb)(up 1 bv)).
Lemma callee_ren M n D ann b ca av cb bv g:rename_formula g(callee M n D ann b ca av cb bv)=
 callee(rename_parameters g M)(rn g n)(rn g D)(rn g ann)(rn g b)(rn g ca)(rn g av)(rn g cb)(rn g bv).
Proof. unfold callee;rewrite ArithmeticBoundedClauseSyntax.block_rename;unfold cert;cbn[rename_formula];
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren,
 up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G M n D ann b B ca av cb bv (c:derives G(cert M n D ann b B ca av cb bv)):derives G(callee M n D ann b ca av cb bv).
Proof. unfold callee;eapply(ArithmeticWitnessAssignments.witnesses G 1 _ _ (fun _=>B)).
 - intros;exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ c)))).
 - rewrite ArithmeticFusedSortGradeInduction.cert_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact c.
Qed.
Lemma open_callee G M n D ann b ca av cb bv X (c:derives G(callee M n D ann b ca av cb bv))
 (go:forall J f B,mv G J f->derives J(cert(rename_parameters f M)(rn f n)(rn f D)(rn f ann)(rn f b)B(rn f ca)(rn f av)(rn f cb)(rn f bv))->derives J(rename_formula f X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact c];unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>1+i)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.

Lemma identify G Q K N F T R budget v r n k C D u Z f U V L H ann b ca av cb bv (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u Z))
 (fn:derives G(ty Q(Succ n)C f(pi U V)))(lk:derives G(get Q C k(pi U V)))(vis:derives G(Eq Z(pi L H)))(hit:derives G(Eq u(lam ann b)))
 (gr:derives G(ranks Q(Succ n)C U V ca av cb bv)):derives G(And(Eq L ann)(cert M n D ann b H ca av cb bv)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(root:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))))).
 pose(amount:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ cfg(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;k;pi U V]1 lk))).
 pose(ds:=ArithmeticFusedResidentSelectedGrades.context_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs loc(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 fn)).
 pose(judgments:=ArithmeticProjectedBinderOffsets.interpret G F(r 0)(r 1)(r 2)(r 3)k D u Z(r 7)(r 8)mf root(and_left _ _ _ pt)(ArithmeticCallBounds.forget_successor _ _ _ amount)ds).
 pose(age:=and_left _ _ _ (and_right _ _ _ loc)).
 pose(formed:=ArithmeticFusedResidentSelectedGrades.at_lookup G Q K N F T R budget v r n k C D u Z f U V L H ca av cb bv rs loc pt fn lk vis gr).
 pose(current:=and_right _ _ _ (and_right _ _ _ pt)).
 assert(actual:derives G(typed M n D(lam ann b)(pi L H))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ current)| |exact(and_right _ _ _ current)];eqs. }
 pose(split0:=ArithmeticFusedRetainedCalleeFormation.invert _ _ _ _ _ _ _ _ _ _ _ _ mm actual formed).
 pose(eqL:=ArithmeticEquality.symmetry _ _ _ (and_left _ _ _ split0)).
 pose(shape:=transitivity _ _ _ _ vis(ArithmeticBinaryConstructors.binary_equal G TPi L H ann H eqL(eq_reflexivity _ _))).
 apply and_intro;[exact eqL|];apply and_intro;[|exact(and_right _ _ _ split0)].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ judgments))];eqs.
Qed.

Lemma at_point G Q K N F T R budget v r n k C D u Z f U V L H ann b ca av cb bv (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(loc:derives G(site Q F v r n k C D u))(pt:derives G(point Q F r n k C D u Z))
 (fn:derives G(ty Q(Succ n)C f(pi U V)))(lk:derives G(get Q C k(pi U V)))(vis:derives G(Eq Z(pi L H)))(hit:derives G(Eq u(lam ann b)))
 (gr:derives G(ranks Q(Succ n)C U V ca av cb bv)):derives G(callee M n D ann b ca av cb bv).
Proof.
 pose(h:=identify G Q K N F T R budget v r n k C D u Z f U V L H ann b ca av cb bv rs loc pt fn lk vis hit gr).
 exact(pack _ _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ h)).
Qed.

Lemma selected G Q K N F T R budget v r n k C D u f U V ann b ca av cb bv (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(loc:derives G(site Q F v r n k C D u))(fn:derives G(ty Q(Succ n)C f(pi U V)))
 (lk:derives G(get Q C k(pi U V)))(hit:derives G(Eq u(lam ann b)))(gr:derives G(ranks Q(Succ n)C U V ca av cb bv)):
 derives G(callee M n D ann b ca av cb bv).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(maps:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ loc))).
 pose(old:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ maps))lk).
 pose(shape:=ArithmeticFusedPathDeclarationRecoveredProduct.reflect G F Zero(Succ k)(r 3)(pi U V)mf old
 (ArithmeticFusedPathDeclarationRecoveredProduct.put _ _ _ _ (eq_reflexivity G(pi U V)))).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc)))|].
 intros J g Z m pt;rewrite callee_ren.
 pose proof(m _ shape)as sh;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in sh.
 pose(prod:=ArithmeticFusedPathDeclarationRecoveredProduct.preserve J(Oren g F)Zero(rn g k)(rn g(r 3))Z
 ltac:(lift m mf ArithmeticTypingOffsetSetup.conditions_rename)(and_right _ _ _ (and_right _ _ _ (and_left _ _ _ pt)))sh).
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 _ _ _ prod);intros H h L B more visible;rewrite callee_ren,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp.
 pose(gh:=fun i=>h(g i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(more _ pt)as p1;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticFusedFutureTypedBinder.prefix_comp,!rename_term_comp in p1.
 rewrite(ArithmeticFusedSymbolicOffsetEvidence.point_ext _ _ (rr h(rr g r))(rr gh r) _ _ _ _ _ _ ltac:(intros;apply rename_term_comp))in p1.
 eapply(at_point H(rename_parameters gh Q)(rename_parameters gh K)(rename_parameters gh N)(Oren gh F)(rn gh T)(rn gh R)(rn gh budget)(rn gh v)(rr gh r)
 (rn gh n)(rn gh k)(rn gh C)(rn gh D)(rn gh u)(rn h Z)(rn gh f)(rn gh U)(rn gh V)L B(rn gh ann)(rn gh b)(rn gh ca)(rn gh av)(rn gh cb)(rn gh bv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ both rs)ltac:(lift both loc ArithmeticFusedOperandScene.scene_ren)p1).
 - pose proof(both _ fn)as d;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in d;exact d.
 - pose proof(both _ lk)as d;rewrite fact_rename in d;cbn[map]in d;rewrite ArithmeticBinaryConstructors.binary_rename in d;exact d.
 - exact visible.
 - pose proof(both _ hit)as d;cbn[rename_formula]in d;rewrite ArithmeticBinaryConstructors.binary_rename in d;exact d.
 - lift both gr ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
End ArithmeticFusedResidentBetaCallee.
Print Assumptions ArithmeticFusedResidentBetaCallee.selected.
