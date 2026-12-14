(** Name the two projected child paths using the lambda and mark that
    actually fired, so the body endpoint is the subject of its substitution. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticPairDeductions ArithmeticRankedRedexProgram
 ArithmeticFusedOccurrenceCopyTree ArithmeticUniformStampObservers ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction
 ArithmeticDevelopedBinderChildren ArithmeticDevelopedBinderPrefix ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedBinderAlignment.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation pre:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation body:=ArithmeticDevelopedBinderChildren.body_path. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation lam:=(binary TLam). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.binder_stamp.
Lemma dest G p x y z (eq:derives G(Eq y z))(path:derives G(pre p x y)):derives G(pre p x z).
Proof.
 pose(cast:=eq_subst G y z(pre(ren S p)(shift_term x)(Var 0))eq).
 unfold inst in cast;rewrite !ArithmeticDevelopedOffsetPrefix.path_sub,!instantiate_shift_term in cast.
 match type of cast with derives _ (pre ?p0 _ _) -> derives _ (pre ?p1 _ _) =>
 rewrite (ArithmeticDevelopedOffsetPrefix.path_ext p0 p _ _ (fun h=>instantiate_shift_term _ _)),(ArithmeticDevelopedOffsetPrefix.path_ext p1 p _ _ (fun h=>instantiate_shift_term _ _))in cast end.
 exact(cast path).
Qed.
Lemma body_dest G p x y z (eq:derives G(Eq y z))(path:derives G(body p x y)):derives G(body p x z).
Proof. eapply or_elim;[exact path|apply or_left;eapply transitivity;[apply here|apply under;exact eq]|apply or_right;eapply dest;[apply under;exact eq|apply here]]. Qed.
Definition alignment p n A t al bl m U v a b:=And(pre p(key n A al)(key m U a))(body p(key(Succ n)t bl)(key(Succ m)v b)).
Lemma alignment_ren p n A t al bl m U v a b f:rename_formula f(alignment p n A t al bl m U v a b)=
 alignment(ren f p)(rn f n)(rn f A)(rn f t)(rn f al)(rn f bl)(rn f m)(rn f U)(rn f v)(rn f a)(rn f b).
Proof. unfold alignment,body;cbn[rename_formula];rewrite !ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren;reflexivity. Qed.
Theorem at_lambda G p n A t g i al bl m F L U v g1 i1 a b (mp:derives G(ArithmeticUniformStampObservers.models p))
 (src:bounds G p n(lam A t)(stamp g i al bl))(dst:bounds G p m F L)(route:derives G(pre p(key n(lam A t)(stamp g i al bl))(key m F L)))
 (head:derives G(Eq F(lam U v)))(label:derives G(Eq L(stamp g1 i1 a b))):derives G(alignment p n A t al bl m U v a b).
Proof.
 pose(found:=ArithmeticDevelopedBinderPrefix.project G p n A t g i al bl m F L mp src dst route).
 eapply(ArithmeticDevelopedBinderChildren.open_children G p(key n A al)(key(Succ n)t bl)m F L _ found).
 intros K f s ext located;rewrite alignment_ren;rewrite !ArithmeticFusedOccurrenceCopyTree.key_ren in located.
 pose proof(ext _ head)as hd;cbn[rename_formula]in hd;rewrite ArithmeticBinaryConstructors.binary_rename in hd.
 pose proof(ext _ label)as lab;cbn[rename_formula]in lab;unfold stamp in lab;rewrite !ArithmeticCallSyntax.pair_rename in lab.
 pose(terms:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ located))hd).
 pose(tags:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ located)))lab).
 pose(leaves:=ArithmeticPairDeductions.second _ _ _ _ _ tags).
 apply and_intro.
 - eapply dest;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ located)))].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;
   [exact(ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ terms)|exact(ArithmeticPairDeductions.first _ _ _ _ _ leaves)]].
 - eapply body_dest;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ located)))].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;
   [exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ terms)|exact(ArithmeticPairDeductions.second _ _ _ _ _ leaves)]].
Qed.
End ArithmeticDevelopedBinderAlignment.
Print Assumptions ArithmeticDevelopedBinderAlignment.at_lambda.
