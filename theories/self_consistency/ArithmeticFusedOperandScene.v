(** The environment for an arbitrary dependent operand. Forming the
    observed product supplies the domain's sort in the destination. Its
    numeral need only occur in that same destination. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandDeclarationMaps ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationHiddenBinder
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicSortedChildren ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticCapturedBinderRows ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticBinaryConstructors ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses ArithmeticFusedOperandVariable
 ArithmeticArgumentPruning ArithmeticBinderSkeletonGrammar.
Module ArithmeticFusedOperandScene.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation ev:=ArithmeticFusedSymbolicOffsetEvidence.evidence. Local Abbreviation dep:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation maps:=ArithmeticFusedOperandDeclarationMaps.maps. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation var:=(unary TVar). Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Opaque iterate.

Definition scene Q F v r n k C D u:=And(win(ceil v)C D)(And(dep(r 0)k n)(And(ev Q F r n k C D u)(maps Q F r n k C D u))).
Lemma scene_ren Q F v r n k C D u f:rename_formula f(scene Q F v r n k C D u)=scene(rename_parameters f Q)(Oren f F)(rn f v)(rr f r)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u).
Proof. unfold scene;cbn[rename_formula];rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren,
 ArithmeticFusedSymbolicOffsetEvidence.ev_ren,ArithmeticFusedOperandDeclarationMaps.maps_ren;reflexivity. Qed.
Lemma scene_sub Q F v r n k C D u f:subst_formula f(scene Q F v r n k C D u)=
 scene(subst_parameters f Q)(ArithmeticTypingOffsetParameters.subst_parameters f F)(subst_term f v)(fun i=>subst_term f(r i))
 (subst_term f n)(subst_term f k)(subst_term f C)(subst_term f D)(subst_term f u).
Proof. unfold scene,ceil;cbn[subst_formula];rewrite ArithmeticFusedSymbolicTargetWindow.window_sub,iterate_subst,ArithmeticFusedSymbolicOffsetEvidence.ev_sub,
 ArithmeticFusedOperandDeclarationMaps.maps_sub;reflexivity. Qed.
Lemma scene_bounded Q F v r n k C D u:bounded(scene Q F v r n k C D u).
Proof. unfold scene;apply bounded_and;[apply bounded_le|apply bounded_and;[apply bounded_eq|apply bounded_and;[apply ArithmeticFusedSymbolicOffsetEvidence.bounded_ev|apply ArithmeticFusedOperandDeclarationMaps.maps_bounded]]]. Qed.

Theorem initial G Q F T R budget v r p q root s D C V (base:basis G Q F T R budget v r p q root s D C)
 (pt:derives G(point Q F r(s 0)(s 2)(s 1)D(s 3)V)):derives G(scene Q F v r(s 0)(s 2)(s 1)D(s 3)).
Proof.
 pose(bounds:=ArithmeticFusedPathDeclarationSortRanks.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 pose(path:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))).
 apply and_intro;[exact(ArithmeticFusedSymbolicTargetWindow.initial G(ceil v)(s 1)D(and_right _ _ _ bounds))|apply and_intro].
 - exact(ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))path).
 - apply and_intro;[eapply ArithmeticFusedSymbolicOffsetEvidence.pack;exact pt|exact(ArithmeticFusedOperandDeclarationMaps.initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ base)].
Qed.

Lemma at_point G Q K N F T R budget v r n k C D u V a b x h ur g c cv
 (res:sup G Q K N F T R budget v r)(w:derives G(win(ceil v)C D))(age:derives G(dep(r 0)k n))
 (prev:derives G(point Q F r n k C D u V))(parent:derives G(maps Q F r n k C D u))(fit:derives G(Le(xt C a)(ceil v)))
 (source:derives G(ty Q(Succ n)C a g))(op:derives G(row K n k u a x h b))(sh:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]))
 (normal:derives G(nf(dst F T R)n b))(dom:derives G(sorted(dst F T R)n D b c cv)):
 derives G(scene Q F v r(Succ n)(Succ k)(xt C a)(xt D b)ur).
Proof.
 pose(ready:=ArithmeticFusedPathDeclarationProductRanks.ready res). pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(size:=ArithmeticFusedPathDeclarationProductRanks.ksize res). pose(credit:=ArithmeticFusedPathDeclarationProductRanks.credit res).
 pose(ba:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ op))(and_right _ _ _ size)).
 pose(bn:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0(and_right _ _ _ op))(and_right _ _ _ size)).
 pose(w1:=ArithmeticFusedSymbolicSortedChildren.extend_window G(ceil v)C D a b w ba). pose(ctx:=ArithmeticFusedPathDeclarationProductWindow.tight G v(xt C a)(xt D b)w1 fit).
 assert(pay:derives G(Le(ceil v)budget))by(exact(transitive _ _ _ _ (height_monotone 1150 1200 ltac:(lia)G v)credit)).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age).
 assert(depth1:derives G(Le(Succ k)(iterate 1200 v)))by(eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(transitive _ _ _ _ cut bn)|eapply transitive with(t:=iterate 1(ceil v));[apply ArithmeticExponentLaws.lower|unfold ceil;rewrite <-iterate_add;apply height_monotone;lia]]).
 apply and_intro;[exact w1|apply and_intro;[exact(ArithmeticFusedSymbolicVariableDepth.lift _ _ _ _ _ _ age(eq_reflexivity _ _)(eq_reflexivity _ _))|apply and_intro]].
 - eapply(ArithmeticFusedPathDeclarationHiddenBinder.point G Q K F budget r n k C D u V a b x h ur c cv);
   [field ready|exact mk|field ready|field ready|exact(transitive _ _ _ _ (and_left _ _ _ size)pay)|field ready|exact age|
   eapply transitive;[exact depth1|eapply transitive;[exact credit|apply increasing]]|eapply transitive;[exact ctx|eapply transitive;[exact credit|apply increasing]]|
   eapply transitive;[exact bn|eapply transitive;[exact pay|apply increasing]]|eapply transitive;[exact ba|eapply transitive;[exact pay|apply increasing]]|
   exact prev|exact op|exact sh|apply and_intro;[exact(and_left _ _ _ dom)|exact normal]|exact(and_right _ _ _ dom)].
 - exact(ArithmeticFusedOperandDeclarationMaps.extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res age w fit prev parent source op sh).
Qed.

Theorem extend G Q K N F T R budget v r n k C D u a b x h ur g c cv
 (res:sup G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(fit:derives G(Le(xt C a)(ceil v)))
 (source:derives G(ty Q(Succ n)C a g))(op:derives G(row K n k u a x h b))(sh:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]))
 (normal:derives G(nf(dst F T R)n b))(dom:derives G(sorted(dst F T R)n D b c cv)):
 derives G(scene Q F v r(Succ n)(Succ k)(xt C a)(xt D b)ur).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ place)))|].
 intros J f V m pt;rewrite scene_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ place)as site;rewrite scene_ren in site.
 pose proof(m _ fit)as fit1;cbn[rename_formula]in fit1;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in fit1.
 exact(at_point J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f n)(rn f k)(rn f C)(rn f D)(rn f u)V(rn f a)(rn f b)(rn f x)(rn f h)(rn f ur)(rn f g)(rn f c)(rn f cv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)(and_left _ _ _ site)(and_left _ _ _ (and_right _ _ _ site))pt
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ site)))fit1 ltac:(lift m source ArithmeticTypedEnvironmentSyntax.typing_rename)
 ltac:(lift m op ArithmeticCapturedBinderRows.row_ren)ltac:(lift m sh fact_rename)ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(lift m dom ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
Qed.
Theorem variable G Q K N F T R budget v r n k C D u name X x h y z d A
 (res:sup G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))(old:derives G(ty Q(Succ n)C(var name)X))
 (subject:derives G(row K n k u(var name)x h y))(classifier:derives G(row K n k u X z d A)):derives G(ty(dst F T R)n D y A).
Proof.
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ place)))|].
 intros J f V m pt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose proof(m _ place)as site;rewrite scene_ren in site.
 pose proof(m _ old)as typed;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in typed.
 pose proof(m _ subject)as rd;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in rd.
 exact(ArithmeticFusedOperandVariable.variable J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f n)(rn f k)(rn f C)(rn f D)(rn f u)V(rn f name)(rn f X)(rn f x)(rn f h)(rn f y)(rn f z)(rn f d)(rn f A)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)(and_left _ _ _ site)(and_left _ _ _ (and_right _ _ _ site))pt
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ site)))typed rd ltac:(lift m classifier ArithmeticCapturedBinderRows.row_ren)).
Qed.
End ArithmeticFusedOperandScene.
Print Assumptions ArithmeticFusedOperandScene.extend.
Print Assumptions ArithmeticFusedOperandScene.variable.
