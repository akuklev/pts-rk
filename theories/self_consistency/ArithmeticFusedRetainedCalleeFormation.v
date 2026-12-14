(** Recover both original formation codes and the body typing of the
    actual lambda carried down a retained path. The current product and
    its dependent codomain are reconstructed from the physical point. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticCallBounds ArithmeticCallCongruence ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticSourceModelWitnesses ArithmeticRankedLookupInterfaces ArithmeticSourceTypedEndpoint ArithmeticFusedCompactVariableOrigin ArithmeticTypedLambdaBody
 ArithmeticFusedZeroHead ArithmeticFusedSpineFormationCases ArithmeticFusedMarkedCalleeHistory ArithmeticCapturedLiteralEntry ArithmeticFusedPathDeclarationHead
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticFusedSymbolicFreshLookup
 ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationRootProduct ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationMatchedProducts ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetParameters
 ArithmeticDigitBounds ArithmeticProjectedInputPrice ArithmeticFusedZeroBinderPrice ArithmeticOffsetContextData ArithmeticTermTowerBounds ArithmeticRankStampNodes
 ArithmeticTypedSourceTransfer ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening ArithmeticSelectedStampWitness ArithmeticFusedSelectedProductFrame.
Module ArithmeticFusedRetainedCalleeFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend). Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation dec:=ArithmeticFusedMarkedCalleeHistory.declaration.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Definition body_fields M n D ann t B ca i cb j:=And(grades M n D ann B ca i cb j)(typed M(Succ n)(xt D ann)t B).
Lemma body_ren M n D ann t B ca i cb j f:rename_formula f(body_fields M n D ann t B ca i cb j)=
 body_fields(rename_parameters f M)(rn f n)(rn f D)(rn f ann)(rn f t)(rn f B)(rn f ca)(rn f i)(rn f cb)(rn f j).
Proof. unfold body_fields;cbn [rename_formula];rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma invert G M n D ann t L B ca i cb j
 (mm:derives G(conditions M))(fn:derives G(typed M n D(lam ann t)(pi L B)))(pr:derives G(grades M n D L B ca i cb j)):
 derives G(And(Eq ann L)(body_fields M n D ann t B ca i cb j)).
Proof.
 pose(ch:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.LamNode n ann t mm (and_right _ _ _ fn)).
 pose(body:=ArithmeticTypedLambdaBody.body G _ _ _ _ n D ann t L B (normal_model _ _ mm)(and_left _ _ _ ch)(and_left _ _ _ fn)).
 pose(eq0:=and_left _ _ _ body). pose(dom:=symmetry _ _ _ eq0).
 apply and_intro;[exact eq0|apply and_intro].
 - eapply ArithmeticFusedSpineFormationCases.change_terms;[exact dom|apply eq_reflexivity|exact pr].
 - apply and_intro;[|exact(and_right _ _ _ ch)].
   pose(ctx:=ArithmeticBinaryConstructors.binary_equal G GExtend D L D ann (eq_reflexivity _ _)dom).
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ body)];eqs.
Qed.

Definition certified M n D ann t B ca i cb j:=
 And(nf M n(pi ann B))(body_fields M n D ann t B ca i cb j).
Theorem at_product G Q F T A budget v r p q root s D C V0 U V ca i cb j ann t L B
 (base:basis G Q F T A budget v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (old:derives G(Eq(r 3)(pi U V)))(ranks:derives G(grades Q(r 0)(r 1)U V ca i cb j))
 (fn:derives G(Eq(s 3)(lam ann t)))(visible:derives G(Eq V0(pi L B))):
 derives G(And(Eq V0(pi ann B))(certified(dst F T A)(s 0)D ann t B ca i cb j)).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base). pose(live:=ArithmeticFusedPathDeclarationHead.physical base).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose(mz:=and_left _ _ _ (and_right _ _ _ rd)).
 pose(st:=and_left _ _ _ live). pose(hit:=and_left _ _ _ (and_right _ _ _ live)). pose(w:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ live))).
 pose(age:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))hit).
 pose(box:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st). pose(bc:=and_left _ _ _ (and_right _ _ _ box)).
 pose(row0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(cap:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ rd(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]0 row0))).
 pose(pay:=ArithmeticFusedPathDeclarationMatchedProducts.target_size _ _ _ _ _ _ _ _ _ rd w bc).
 pose(inc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ rd).
 pose(pr:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ inc ranks).
 pose(value:=and_left _ _ _ point).
 assert(displaced:derives G(off F Zero(s 2)(pi U V)(pi L B))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ value))];eqs. }
 pose(formed:=ArithmeticFusedPathDeclarationProductTransport.transport G F (r 0)(r 1)(s 2)D U V L B ca i cb j mf
    (and_left _ _ _ value)(ArithmeticCallBounds.forget_successor _ _ _ cap)pay pr displaced).
 pose(at_depth:=ArithmeticFusedPathDeclarationRootProduct.retime _ _ _ _ _ _ _ _ _ _ _ age formed).
 pose(current:=and_right _ _ _ (and_right _ _ _ point)).
 assert(actual:derives G(typed(dst F T A)(s 0)D(lam ann t)(pi L B))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ current)| |exact(and_right _ _ _ current)];eqs. }
 pose(out:=invert G(dst F T A)(s 0)D ann t L B ca i cb j mz actual at_depth).
 pose(eq1:=transitivity _ _ _ _ visible (ArithmeticBinaryConstructors.binary_equal G TPi L B ann B
   (symmetry _ _ _ (and_left _ _ _ out))(eq_reflexivity _ _))).
 pose(judgments:=ArithmeticProjectedBinderOffsets.interpret G F (r 0)(r 1)(r 2)(r 3)(s 2)D(s 3)V0(r 7)(r 8)
   mf ltac:(field rd)value (ArithmeticCallBounds.forget_successor _ _ _ cap)pay).
 apply and_intro;[exact eq1|apply and_intro;[|exact(and_right _ _ _ out)]].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ judgments))];eqs.
Qed.

Theorem at_point G Q F T A budget v r p q root s D C V0 U V ca i cb j ann t Z
 (base:basis G Q F T A budget v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (old:derives G(Eq(r 3)(pi U V)))(ranks:derives G(grades Q(r 0)(r 1)U V ca i cb j))
 (fn:derives G(Eq(s 3)(lam ann t)))
 (use:forall J f B,mv G J f->derives J(Eq(rn f V0)(pi(rn f ann)B))->
  derives J(certified(rename_parameters f(dst F T A))(rn f(s 0))(rn f D)(rn f ann)(rn f t)B(rn f ca)(rn f i)(rn f cb)(rn f j))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose(value:=and_left _ _ _ point).
 pose(shape:=ArithmeticFusedPathDeclarationRecoveredProduct.preserve G F Zero(s 2)(r 3)V0 mf
   (and_right _ _ _ (and_right _ _ _ value))(ArithmeticFusedPathDeclarationRecoveredProduct.put _ _ _ _ old)).
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G V0 _ shape);intros J f L B m vis.
 pose(bas:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base).
 pose proof(m _ old)as old1;cbn [rename_formula] in old1;rewrite ArithmeticBinaryConstructors.binary_rename in old1.
 pose proof(m _ fn)as fn1;cbn [rename_formula] in fn1;rewrite ArithmeticBinaryConstructors.binary_rename in fn1.
 pose(done0:=at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bas
   ltac:(let z:=fresh in pose proof(m _ point)as z;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in z;exact z)
   old1 ltac:(let z:=fresh in pose proof(m _ ranks)as z;rewrite ArithmeticRankedLookupInterfaces.grades_ren in z;exact z)fn1 vis).
 exact(use J f B m (and_left _ _ _ done0)(and_right _ _ _ done0)).
Qed.
Theorem at_mark G X table name level g al bl height body Q F T A budget v r p q root s D C V0 U V ca i cb j ann t Z
 (base:basis G Q F T A budget v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (model_eq:ArithmeticSelectedStampWitness.obs X=Q)
 (signed:derives G(ArithmeticFusedSelectedProductFrame.functional X table(r 0)(r 1)(r 2)(r 3)name level U body V ca i cb j g al bl height))
 (fn:derives G(Eq(s 3)(lam ann t)))
 (use:forall J f B,mv G J f->derives J(Eq(rn f V0)(pi(rn f ann)B))->
  derives J(certified(rename_parameters f(dst F T A))(rn f(s 0))(rn f D)(rn f ann)(rn f t)B(rn f ca)(rn f i)(rn f cb)(rn f j))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 subst Q.
 eapply (at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ U V ca i cb j ann t Z base point);[field signed|field signed|exact fn|exact use].
Qed.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma input_bounds G Q F T A budget v r p q root s D C V0 U V ca i cb j ann t B
 (base:basis G Q F T A budget v r p q root s D C)(point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (old:derives G(Eq(r 3)(pi U V)))(ranks:derives G(grades Q(r 0)(r 1)U V ca i cb j))
 (fn:derives G(Eq(s 3)(lam ann t)))(visible:derives G(Eq V0(pi ann B))):
 derives G(And(Le(s 2)(s 0))(And(Le(s 0)v)(And(Le(s 3)v)(And(Le t v)(Le B(it 85 v)))))).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base). pose(live:=ArithmeticFusedPathDeclarationHead.physical base).
 pose(small:=ArithmeticFusedPathDeclarationHead.small base).
 pose(cs:=and_left _ _ _ small). pose(cn:=and_right _ _ _ small).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose(st:=and_left _ _ _ live). pose(hit:=and_left _ _ _ (and_right _ _ _ live)).
 pose(age:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))hit).
 pose(box:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st).
 pose(row0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(k0:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]0 row0)).
 pose(x0:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]1 row0)).
 pose(xb:=transitive _ _ _ _ x0 cs). pose(kb:=transitive _ _ _ _ k0 cs).
 pose(cap:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ rd k0).
 pose(ua:=and_left _ _ _ (and_left _ _ _ ranks)). pose(vb:=and_left _ _ _ (and_right _ _ _ ranks)).
 pose(boundU:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 ua)cn).
 pose(boundV:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 vb)cn).
 pose(boundN:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 ua)cn).
 assert(product_size:derives G(Le(r 3)(it 64 v))).
 { eapply left_equality;[apply symmetry;exact old|].
   eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two _ _ (ArithmeticOffsetContextData.binary_subst TPi) eq_refl G U V v boundU boundV)|].
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 pose(offs:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ point))).
 pose(input:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd))))).
 pose(pr:=ArithmeticProjectedInputPrice.direct G F(r 0)(r 1)(r 3)(unary TSort(r 7))(s 2)V0 mf
   (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ input)))(ArithmeticCallBounds.forget_successor _ _ _ cap)offs).
 pose(top:=ArithmeticTermTowerBounds.increasing 64 G v).
 pose(grow:=ArithmeticProjectedInputPrice.offset_cost G (s 2)(r 0)(r 3)(it 64 v)
   (transitive _ _ _ _ kb top)(transitive _ _ _ _ boundN top)product_size).
 apply and_intro;[eapply right_equality;[exact age|apply ArithmeticDigitBounds.extend_left]|].
 apply and_intro;[exact(transitive _ _ _ _ (and_left _ _ _ box)cn)|apply and_intro;[exact xb|]].
 apply and_intro.
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|].
   eapply left_equality;[exact fn|exact xb].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|].
   eapply left_equality;[exact visible|]. change 85 with (21+64);rewrite ArithmeticTermTowerBounds.iterate_add.
   exact(transitive _ _ _ _ pr grow).
Qed.
End ArithmeticFusedRetainedCalleeFormation.
Print Assumptions ArithmeticFusedRetainedCalleeFormation.at_product.
Print Assumptions ArithmeticFusedRetainedCalleeFormation.at_point.
Print Assumptions ArithmeticFusedRetainedCalleeFormation.at_mark.
Print Assumptions ArithmeticFusedRetainedCalleeFormation.input_bounds.
