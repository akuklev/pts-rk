(** Reindex the booking scene for the source context expected by the
    registered endpoint. The grant supplies the source-path model. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticDevelopedFrameBetaQueries ArithmeticDevelopedPhysicalStructuralRules
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedSelectedPathContext
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedSourcePolicy.
Module ArithmeticDevelopedSelectedPathScene.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation ctrl:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation offset:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Definition template Q F v r n k D u :=
 scene(rename_parameters S Q)(offset S F)(shift_term v)(ctrl S r)(shift_term n)(shift_term k)
      (Var 0)(shift_term D)(shift_term u).
Local Lemma instance Q F v r n k C D u:
 inst C(template Q F v r n k D u)=scene Q F v r n k C D u.
Proof.
 unfold inst,template;rewrite ArithmeticFusedOperandScene.scene_sub,parameters_inst,
  ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term.
 apply ArithmeticDevelopedFrameBetaQueries.scene_ext;intro i;apply instantiate_shift_term.
Qed.

Theorem at_child G X Z P w I U D V T oh th s p x A l ux br g h n raw lab Q F v r k D0 u
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V T oh th))
 (reg:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w s x l ux br A g h))
 (track:ArithmeticDevelopedRegisteredChildren.track G p(s 4)ux br n raw lab)
 (root:derives G(Eq n(w 3)))
 (place:derives G(scene Q F v r(w 3)k(w 1)D0 u)):
 derives G(scene Q F v r n k(s 1)D0 u).
Proof.
 pose(child:=ArithmeticDevelopedSelectedPathContext.at_grant G X Z P w I U D V T oh th s p x A l ux br g h n raw lab auth reg track root).
 pose(context_eq:=symmetry _ _ _ (and_left _ _ _ child)).
 pose(change_context:=eq_subst G(w 1)(s 1)(template Q F v r n k D0 u)context_eq).
 rewrite !instance in change_context.
 apply change_context.
 exact(ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ root)place).
Qed.
End ArithmeticDevelopedSelectedPathScene.
Print Assumptions ArithmeticDevelopedSelectedPathScene.at_child.
