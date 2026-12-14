(** Sign a hidden classifier at any context of the original typing
    induction. The declaration and actual lifted operand have the same
    grade in the freshly chosen observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTermTowerBounds ArithmeticFusedBinderOffsetRoom ArithmeticFusedBinderLexicalScene ArithmeticFusedBinderContextTrack ArithmeticFusedBinderOffsetPrice ArithmeticFusedOperandScene
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticProjectedBinderOffsets ArithmeticFixedOriginInterpretation
 ArithmeticWorkerBodyLabelledLambda ArithmeticFactTransport ArithmeticAdditionCancellation ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedStampSupply ArithmeticDevelopedRetainedGrades
 ArithmeticDevelopedCapturedLive ArithmeticDevelopedPaidClassifier ArithmeticDevelopedClassifierNormal ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses
 ArithmeticParallelPassObservation ArithmeticArgumentPruning.
Module ArithmeticFusedBinderCapturedSeed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config.
Local Abbreviation scene:=ArithmeticFusedBinderLexicalScene.scene. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation sort0:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation Oamt:=ArithmeticTypingOffsetParameters.amount. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation small:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation rn:=rename_term.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation offer:=ArithmeticDevelopedPaidClassifier.offer.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Opaque iterate.
Lemma operand_grade G Q K N F T R budget v r n k C D u V t A
 (rs:res G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))
 (point:derives G(pt Q F r n k C D u V))(op:derives G(ty Q(Succ n)C t A)):
 derives G(sort0(dst F T R)n D V(r 7)(r 8)).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs).
 pose(alloc:=and_left _ _ _(and_right _ _ _(and_right _ _ _ rd))). pose(mf:=and_left _ _ _ alloc).
 pose(orig:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ rd))))).
 pose(site:=and_left _ _ _ place). pose(age:=and_left _ _ _(and_right _ _ _ site)).
 pose(bounds:=ArithmeticFusedBinderOffsetRoom.at_typing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs place op).
 pose(ok:=and_left _ _ _ bounds). pose(seed:=and_right _ _ _ bounds).
 pose(val:=ArithmeticProjectedBinderOffsets.interpret G F(r 0)(r 1)(r 2)(r 3)k D u V(r 7)(r 8)mf orig(and_left _ _ _ point)ok seed).
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _(and_right _ _ _ val))];repeat first[split|exact tt|apply eq_reflexivity|exact age].
 - exact(ArithmeticTypingOffsetModels.old_fact G F Natural _ mf(and_right _ _ _(and_right _ _ _ orig))).
Qed.
Theorem seed G Q K N F T R budget v r n k C D u V t A c cap W p S H ranks choices binders
 (M:=dst F T R)(X:=Settings M H ranks choices binders)
 (rs:res G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(point:derives G(pt Q F r n k C D u V))
 (op:derives G(ty Q(Succ n)C t A))(formed:derives G(ty M(Succ n)C A(srt c)))
 (size:derives G(small Q W))(root:derives G(Le(r 2)W))(credit:derives G(Le(r 8)cap))(pass:derives G(fr p))
 (marks:derives G(ArithmeticSelectedStampLeaves.ready X))(decl:derives G(ArithmeticSelectedDeclarationHead.inputs S H M)):
 ArithmeticDevelopedCapturedLive.seed G X S n k C D A c u V(r 7)(r 8)cap(iterate 21 W)p.
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mq:=and_left _ _ _ rd). pose(mm:=and_left _ _ _(and_right _ _ _ rd)).
 pose(site:=and_left _ _ _ place). pose(age:=and_left _ _ _(and_right _ _ _ site)). pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age).
 pose(bound:=fun i=>ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing[Succ n;C;t;A]i op).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _(bound 0)). pose(nw:=transitive _ _ _ _ nn(and_right _ _ _ size)).
 pose(arg:=and_right _ _ _(and_right _ _ _ point)). pose(dom:=ArithmeticDevelopedRetainedGrades.original _ _ _ _ _ _ _ rd).
 pose(base:=ArithmeticSelectedDeclarationHead.introduce G S H M(r 0)(r 1)(r 3)(r 7)(r 8)decl(and_left _ _ _ dom)(and_right _ _ _ dom)).
 pose(track:=ArithmeticFusedBinderContextTrack.at_occurrence G Q M H(r 8)(r 0)(xt(r 1)(r 3))n k C t A mq(ArithmeticFusedPathDeclarationProductRanks.incl rs)
 (and_right _ _ _(and_right _ _ _(and_right _ _ _ marks)))base(and_right _ _ _ place)cut op).
 constructor;[exact marks|exact decl| |exact formed|exact track|exact(and_right _ _ _ arg)|exact(and_left _ _ _ arg)| |exact cut|exact credit| | | |exact pass].
 - exact(ArithmeticDevelopedClassifierNormal.fixed G Q M v(Succ n)C t A mq mm(ArithmeticFusedPathDeclarationProductRanks.qsize rs)(ArithmeticFusedPathDeclarationProductRanks.paid rs)op).
 - exact(operand_grade _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs place point op).
 - exact(transitive _ _ _ _ nw(increasing 21 G W)).
 - exact(ArithmeticFusedBinderOffsetPrice.at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ rd point age nn nw root).
 - eapply transitive;[exact(bound 3)|eapply transitive;[exact(and_right _ _ _ size)|apply increasing]].
Qed.
Theorem launch G Q K N F T R budget v r n k C D u t A c cap W p Z
 (rs:res G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(op:derives G(ty Q(Succ n)C t A))
 (formed:derives G(ty(dst F T R)(Succ n)C A(srt c)))(size:derives G(small Q W))(root:derives G(Le(r 2)W))
 (credit:derives G(Le(r 8)cap))(pass:derives G(fr p))(go:offer G p(iterate 21 W)n k u A cap Z):derives G Z.
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(site:=and_left _ _ _ place).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ site)))|].
 intros J f V m point.
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m rs).
 pose proof(m _ place)as pl;rewrite ArithmeticFusedBinderLexicalScene.scene_ren in pl.
 pose proof(m _ op)as source;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in source.
 pose proof(m _ formed)as form;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in form.
 pose proof(m _ size)as sz;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren in sz.
 pose proof(m _ pass)as pp;rewrite ArithmeticParallelPassObservation.frame_rename in pp.
 pose(offer1:=ArithmeticDevelopedPaidClassifier.carry _ _ _ _ _ _ _ _ _ _ _ m go).
 rewrite iterate_rename in offer1.
 eapply(ArithmeticSelectedStampSupply.supply J(dst(Oren f F)(rn f T)(rn f R)) _ (and_left _ _ _(and_right _ _ _(ArithmeticFusedPathDeclarationProductRanks.ready rs1)))).
 intros L g S1 H ranks sel bind more P marks decl _ _.
 pose(rs2:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs1).
 pose proof(more _ form)as ff;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ff.
 pose(root1:=m _ root). pose(cr1:=m _ credit).
 pose(seed0:=seed L _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g V)(rn g(rn f t))(rn g(rn f A))(rn g(rn f c))(rn g(rn f cap))(rn g(rn f W))(rr g(rr f p)) S1 H ranks sel bind
 rs2 ltac:(lift more pl ArithmeticFusedBinderLexicalScene.scene_ren)ltac:(lift more point ArithmeticFusedSymbolicOffsetEvidence.point_ren)
 ltac:(lift more source ArithmeticTypedEnvironmentSyntax.typing_rename)ff ltac:(lift more sz ArithmeticFusedPathDeclarationSquarePrice.bounds_ren)(more _ root1)(more _ cr1)
 ltac:(lift more pp ArithmeticParallelPassObservation.frame_rename)marks decl).
 destruct seed0.
 eapply(ArithmeticDevelopedPaidClassifier.at_track L (Settings P H ranks sel bind) S1);try eassumption.
 pose(next:=ArithmeticDevelopedPaidClassifier.carry _ _ _ _ _ _ _ _ _ _ _ more offer1);rewrite iterate_rename in next;exact next.
Qed.
End ArithmeticFusedBinderCapturedSeed.
Print Assumptions ArithmeticFusedBinderCapturedSeed.launch.
