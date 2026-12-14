(** The same declaration is seen through two offsets, one before and one
    after substitution. Its signed formation thus fixes both caller sort
    codes and their numerical values even beneath a retained binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticFusedBinderLexicalScene ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticSelectedVariableClassifier ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFactTransport
 ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationGap
 ArithmeticFusedPathDeclarationProductTransport ArithmeticFusedPathDeclarationRootProduct ArithmeticRankedLookupInterfaces ArithmeticFusedSymbolicFreshLookup
 ArithmeticTypingContext ArithmeticRankStampNodes ArithmeticTypedSourceTransfer ArithmeticTypingFunctionality ArithmeticWorkerBodyLabelledLambda

 ArithmeticTypingOffsetOrigin ArithmeticFusedPathDeclarationApplicationSource.
Module ArithmeticFusedBinderSelectedGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rs0:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedBinderLexicalScene.scene.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam).
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation sort0:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].

Lemma raw_type G Q K N F T R budget v r n k C D u V name X W S y
 (rs:rs0 G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(point:derives G(pt Q F r n k C D u V))
 (idx:derives G(num Q name k))(op:derives G(ty Q(Succ n)C(var name)X))
 (table:derives G(model W S(Succ W)))(raw:derives G(fact S(Succ W)Substitute[k;u;X;y])):derives G(Eq y V).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs).
 pose(mq:=and_left _ _ _ rd). pose(mf:=and_left _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _ rd)))).
 pose(maps:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ place)))).
 pose(lk:=and_right _ _ _(ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ mq idx op)).
 pose(last:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ (and_left _ _ _(and_right _ _ _ maps))lk).
 pose(before:=and_right _ _ _(and_right _ _ _(and_left _ _ _ point))).
 pose(fit:=ArithmeticCallBounds.forget_successor _ _ _(ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ rd
  (ArithmeticDiscreteOrder.reflects _ _ _(field_bound _ _ _ Lookup[C;k;X]1 lk)))).
 exact(ArithmeticFusedPathDeclarationGap.cancel G F(r 0)k(r 3)V X W S u y mf table fit
   (ArithmeticFusedPathDeclarationSelected.scope_root _ _ _ _ _ _ _ rd)before last raw).
Qed.

Lemma source G Q K N F T R budget v r n k C D u name X Y U V ca i cb j
 (rs:rs0 G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(idx:derives G(num Q name k))
 (op:derives G(ty Q(Succ n)C(var name)(pi X Y)))(old:derives G(Eq(r 3)(pi U V)))(grade:derives G(ranks Q(r 0)(r 1)U V ca i cb j)):
 derives G(ranks(dst F T R)(Succ n)C X Y ca i cb j).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mq:=and_left _ _ _ rd).
 pose(mf:=and_left _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _ rd)))).
 pose(site:=and_left _ _ _ place). pose(age:=and_left _ _ _(and_right _ _ _ site)).
 pose(maps:=and_right _ _ _(and_right _ _ _(and_right _ _ _ site))).
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)op).
 pose(pref:=imp_elim _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ maps)))wf).
 pose(lk:=and_right _ _ _(ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ mq idx op)).
 pose(last:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ (and_left _ _ _(and_right _ _ _ maps))lk).
 assert(off:derives G(ArithmeticTypingOffsetOrigin.offset F Zero(Succ k)(pi U V)(pi X Y))).
 { eapply ArithmeticFactTransport.transport;[|exact last];eqs. }
 pose(size:=ArithmeticFusedPathDeclarationSourcePrefix.room _ _ _ _ _ _ _ _ rd(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 op)).
 pose(limit:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ rd(ArithmeticDiscreteOrder.reflects _ _ _(field_bound _ _ _ Lookup[C;k;pi X Y]1 lk))).
 pose(pr:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ rd)grade).
 pose(at_offset:=ArithmeticFusedPathDeclarationProductTransport.transport G F(r 0)(r 1)(Succ k)C U V X Y ca i cb j mf pref limit size pr off).
 exact(ArithmeticFusedPathDeclarationRootProduct.retime _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedSymbolicVariableDepth.lift _ _ _ _ _ _ age(eq_reflexivity _ _)(eq_reflexivity _ _))at_offset).
Qed.

Lemma same G M n C t a i b j (mm:derives G(conditions M))(first:derives G(sort0 M n C t a i))(second:derives G(sort0 M n C t b j)):
 derives G(And(Eq a b)(Eq i j)).
Proof.
 apply and_intro;[eapply ArithmeticTypingFunctionality.grade_unique;[exact(original_model _ _ mm)|exact(normal_model _ _ mm)|exact(and_left _ _ _ first)|exact(and_left _ _ _ second)]|
 exact(ArithmeticWorkerBodyLabelledLambda.sorted_unique G M n C t a i b j mm first second)].
Qed.

Definition matches a i b j c x d y:=And(And(Eq a c)(Eq i x))(And(Eq b d)(Eq j y)).
Lemma caller G Q K N F T R budget v r n k C D u name X Y U V ca i cb j a x b y
 (rs:rs0 G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(idx:derives G(num Q name k))
 (op:derives G(ty Q(Succ n)C(var name)(pi X Y)))(old:derives G(Eq(r 3)(pi U V)))(grade:derives G(ranks Q(r 0)(r 1)U V ca i cb j))
 (parts:derives G(ranks Q(Succ n)C X Y a x b y)):derives G(matches ca i cb j a x b y).
Proof.
 pose(at_call:=source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs place idx op old grade).
 pose(own:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.incl rs)parts).
 pose(mm:=and_left _ _ _(and_right _ _ _(ArithmeticFusedPathDeclarationProductRanks.ready rs))).
 apply and_intro;eapply same;[exact mm|exact(and_left _ _ _ at_call)|exact(and_left _ _ _ own)|exact mm|exact(and_right _ _ _ at_call)|exact(and_right _ _ _ own)].
Qed.
Lemma application_grades G Q N j n C f a X U V c i d h tr hc ha (parts:derives G(mix Q N j n C f a X U V c i d h tr hc ha)):
 derives G(ranks Q n C U V c i d h).
Proof.
 apply and_intro;apply and_intro;[eapply and_left;eapply and_left;do 2 eapply and_right;exact parts|field parts|
 eapply and_left;eapply and_left;do 3 eapply and_right;exact parts|field parts].
Qed.
End ArithmeticFusedBinderSelectedGrades.
Print Assumptions ArithmeticFusedBinderSelectedGrades.raw_type.
Print Assumptions ArithmeticFusedBinderSelectedGrades.caller.
