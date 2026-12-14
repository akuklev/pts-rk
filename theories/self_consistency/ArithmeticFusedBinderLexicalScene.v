(** The physical starting context and all contexts reached by the typing
    induction carry the same selected source declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticFusedBinderContextOrigin ArithmeticFusedPathDeclarationHead
 ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetSite ArithmeticCapturedBinderRows ArithmeticCheckerFacts
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticBinaryConstructors ArithmeticTypingOffsetParameters
 ArithmeticParallelPassObservation ArithmeticOffsetContextData.
Module ArithmeticFusedBinderLexicalScene.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation route:=ArithmeticFusedBinderContextOrigin.route.
Local Abbreviation bare:=ArithmeticFusedOperandScene.scene. Local Abbreviation rn:=rename_term.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sort0:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Definition scene Q F v (r:nat->term)n k C D u:=And(bare Q F v r n k C D u)(route Q(r 0)(xt(r 1)(r 3))n k C).
Lemma scene_ren Q F v r n k C D u f:rename_formula f(scene Q F v r n k C D u)=scene(rename_parameters f Q)(Oren f F)(rn f v)(rr f r)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u).
Proof. unfold scene;cbn[rename_formula];rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticFusedBinderContextOrigin.route_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma scene_sub Q F v r n k C D u f:subst_formula f(scene Q F v r n k C D u)=scene(subst_parameters f Q)(ArithmeticTypingOffsetParameters.subst_parameters f F)(subst_term f v)(fun j=>subst_term f(r j))(subst_term f n)(subst_term f k)(subst_term f C)(subst_term f D)(subst_term f u).
Proof. unfold scene;cbn[subst_formula];rewrite ArithmeticFusedOperandScene.scene_sub,ArithmeticFusedBinderContextOrigin.route_sub,ArithmeticOffsetContextData.binary_subst;reflexivity. Qed.
Lemma scene_bounded Q F v r n k C D u:bounded(scene Q F v r n k C D u).
Proof. apply bounded_and;[apply ArithmeticFusedOperandScene.scene_bounded|apply ArithmeticFusedBinderContextOrigin.route_bounded]. Qed.
Theorem initial G Q F T R budget v r p q root s D C V (base:ArithmeticFusedPathDeclarationHead.basis G Q F T R budget v r p q root s D C)
 (point:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V)):derives G(scene Q F v r(s 0)(s 2)(s 1)D(s 3)).
Proof.
 apply and_intro;[exact(ArithmeticFusedOperandScene.initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base point)|].
 pose(cut:=ArithmeticFusedPathDeclarationHead.cut0 base).
 pose(age:=and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base)).
 eapply ArithmeticFusedBinderContextOrigin.anchor;[|exact(ArithmeticFusedPathDeclarationHead.ctx base)|].
 - eapply transitivity;[apply symmetry;exact age|eapply transitivity;[apply addition_right;exact cut|apply arithmetic,addition_zero]].
 - eapply ArithmeticFusedBinderContextOrigin.retained;[exact(and_left _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))|exact cut|exact(and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base)))].
Qed.
Theorem extend G Q K N F T R budget v r n k C D u a b x h ur g c cv
 (res:ArithmeticFusedPathDeclarationProductRanks.resources G Q K N F T R budget v r)(place:derives G(scene Q F v r n k C D u))
 (fit:derives G(Le(xt C a)(ArithmeticFusedPathDeclarationProductWindow.ceiling v)))
 (source:derives G(ty Q(Succ n)C a g))(op:derives G(row K n k u a x h b))(sh:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]))
 (normal:derives G(nf(dst F T R)n b))(dom:derives G(sort0(dst F T R)n D b c cv)):
 derives G(scene Q F v r(Succ n)(Succ k)(xt C a)(xt D b)ur).
Proof.
 apply and_intro.
 - eapply ArithmeticFusedOperandScene.extend;[exact res|exact(and_left _ _ _ place)|exact fit|exact source|exact op|exact sh|exact normal|exact dom].
 - apply ArithmeticFusedBinderContextOrigin.extend;[exact(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))|exact(and_right _ _ _ place)].
Qed.
End ArithmeticFusedBinderLexicalScene.
Print Assumptions ArithmeticFusedBinderLexicalScene.extend.
