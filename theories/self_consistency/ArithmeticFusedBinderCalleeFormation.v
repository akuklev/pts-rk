(** At the selected variable, the literal offset point transports the two
    original product grades to the actual abstraction, including under the
    binders traversed by the auxiliary typing induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax
 ArithmeticSourceModelWitnesses ArithmeticFusedBinderOffsetRoom ArithmeticFusedBinderLexicalScene ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedSymbolicFreshLookup ArithmeticRankedLookupInterfaces ArithmeticTypingOffsetOrigin
 ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationRootProduct ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedCompactVariableOrigin ArithmeticBinaryConstructors ArithmeticProjectedBinderOffsets ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSelectedStampWitness ArithmeticFusedSelectedProductFrame.
Module ArithmeticFusedBinderCalleeFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rs0:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedBinderLexicalScene.scene.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Theorem at_product G Q K N F T R budget v r n k C D u V0 op X U V ca i cb j ann t L B
 (rs:rs0 G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(point:derives G(pt Q F r n k C D u V0))
 (typed_op:derives G(ty Q(Succ n)C op X))(old:derives G(Eq(r 3)(pi U V)))(ranks:derives G(grades Q(r 0)(r 1)U V ca i cb j))
 (fn:derives G(Eq u(lam ann t)))(visible:derives G(Eq V0(pi L B))):
 derives G(And(Eq V0(pi ann B))(cert(dst F T R)n D ann t B ca i cb j)).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs).
 pose(limits:=ArithmeticFusedBinderOffsetRoom.at_typing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs place typed_op).
 pose(cap:=and_left _ _ _ limits). pose(pay:=and_right _ _ _ limits).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose(mz:=and_left _ _ _ (and_right _ _ _ rd)).
 pose(age:=and_left _ _ _(and_right _ _ _(and_left _ _ _ place))).
 pose(inc:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ rd).
 pose(pr:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ inc ranks).
 pose(value:=and_left _ _ _ point).
 assert(displaced:derives G(ArithmeticTypingOffsetOrigin.offset F Zero k(pi U V)(pi L B))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ value))];eqs. }
 pose(formed:=ArithmeticFusedPathDeclarationProductTransport.transport G F (r 0)(r 1)k D U V L B ca i cb j mf
    (and_left _ _ _ value)cap pay pr displaced).
 pose(at_depth:=ArithmeticFusedPathDeclarationRootProduct.retime _ _ _ _ _ _ _ _ _ _ _ age formed).
 pose(current:=and_right _ _ _ (and_right _ _ _ point)).
 assert(actual:derives G(ArithmeticFusedCompactVariableOrigin.typed(dst F T R)n D(lam ann t)(pi L B))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ current)| |exact(and_right _ _ _ current)];eqs. }
 pose(out:=ArithmeticFusedRetainedCalleeFormation.invert G(dst F T R)n D ann t L B ca i cb j mz actual at_depth).
 pose(eq1:=transitivity _ _ _ _ visible (ArithmeticBinaryConstructors.binary_equal G TPi L B ann B
   (symmetry _ _ _ (and_left _ _ _ out))(eq_reflexivity _ _))).
 pose(judgments:=ArithmeticProjectedBinderOffsets.interpret G F (r 0)(r 1)(r 2)(r 3)k D u V0(r 7)(r 8)
   mf ltac:(field rd)value cap pay).
 apply and_intro;[exact eq1|apply and_intro;[|exact(and_right _ _ _ out)]].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ judgments))];eqs.
Qed.

Theorem at_mark G label table name level g al bl height body Q K N F T R budget v r n k C D u V0 op X U V ca i cb j ann t Z
 (rs:rs0 G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(point:derives G(pt Q F r n k C D u V0))
 (typed_op:derives G(ty Q(Succ n)C op X))(model_eq:ArithmeticSelectedStampWitness.obs label=Q)
 (signed:derives G(ArithmeticFusedSelectedProductFrame.functional label table(r 0)(r 1)(r 2)(r 3)name level U body V ca i cb j g al bl height))
 (fn:derives G(Eq u(lam ann t)))
 (use:forall J f B,mv G J f->derives J(Eq(rn f V0)(pi(rn f ann)B))->
  derives J(cert(rename_parameters f(dst F T R))(rn f n)(rn f D)(rn f ann)(rn f t)B(rn f ca)(rn f i)(rn f cb)(rn f j))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 subst Q. pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose(value:=and_left _ _ _ point).
 assert(old:derives G(Eq(r 3)(pi U V)))by field signed.
 assert(ranks:derives G(grades(ArithmeticSelectedStampWitness.obs label)(r 0)(r 1)U V ca i cb j))by field signed.
 pose(shape:=ArithmeticFusedPathDeclarationRecoveredProduct.preserve G F Zero k(r 3)V0 mf
   (and_right _ _ _ (and_right _ _ _ value))(ArithmeticFusedPathDeclarationRecoveredProduct.put _ _ _ _ old)).
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G V0 _ shape);intros J f L B m vis.
 pose(res:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs).
 pose proof(m _ old)as old1;cbn [rename_formula] in old1;rewrite ArithmeticBinaryConstructors.binary_rename in old1.
 pose proof(m _ fn)as fn1;cbn [rename_formula] in fn1;rewrite ArithmeticBinaryConstructors.binary_rename in fn1.
 pose(done0:=at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res
   ltac:(lift m place ArithmeticFusedBinderLexicalScene.scene_ren)
   ltac:(lift m point ArithmeticFusedSymbolicOffsetEvidence.point_ren)
   ltac:(lift m typed_op ArithmeticTypedEnvironmentSyntax.typing_rename)
   old1 ltac:(lift m ranks ArithmeticRankedLookupInterfaces.grades_ren)fn1 vis).
 exact(use J f B m (and_left _ _ _ done0)(and_right _ _ _ done0)).
Qed.
End ArithmeticFusedBinderCalleeFormation.
Print Assumptions ArithmeticFusedBinderCalleeFormation.at_mark.
