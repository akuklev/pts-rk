(** Equality and substitution for the original registered occurrence and its
    physical key. These transports use only the syntax of the registration. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticDevelopedRegisteredChildren ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition
 ArithmeticFusedSelectedContext ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent
 ArithmeticFusedOccurrenceCopyTree ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup
 ArithmeticCallCongruence ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRegisteredSubject.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation key := ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation reg := ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation rn := rename_term.
Local Abbreviation rx := ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp := ArithmeticOffsetSubstitutionSetup.rename_parameters.
Lemma reg_ext X Z P w v addr a t l u m T g h (wv:forall i,w i=v i)(ad:forall i,addr i=a i):
 reg X Z P w addr t l u m T g h=reg X Z P v a t l u m T g h.
Proof.
 unfold reg,ArithmeticFusedSelectedIndexedQuery.contents,ArithmeticFusedSelectedIndexedQuery.occurrence,ArithmeticFusedSelectedIndexedQuery.path,
 ArithmeticFusedSelectedIndexedPosition.position,ArithmeticFusedSelectedIndexedPosition.anchor,ArithmeticFusedSelectedContext.state,
 ArithmeticFusedSelectedQuerySource.width,ArithmeticFusedSelectedQuerySource.box,ArithmeticOccurrenceCopyDescent.move,
 ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;repeat rewrite ad;repeat rewrite wv;reflexivity.
Qed.

Lemma reg_inst X Z P w a t l u m W g h:
 inst t(reg(rx S X)(rn S Z)(rp S P)(ren S w)(ren S a)(Var 0)(rn S l)(rn S u)(rn S m)(rn S W)(rn S g)(rn S h))=
 reg X Z P w a t l u m W g h.
Proof.
 unfold inst,reg;rewrite ArithmeticFusedSelectedIndexedQuery.contents_sub,ArithmeticSelectedStampWitness.sub_shift,ArithmeticOffsetSubstitutionSetup.parameters_inst;
 repeat rewrite instantiate_shift_term;exact(reg_ext X Z P(sub(replace_zero t)(ren S w))w(sub(replace_zero t)(ren S a))a t l u m W g h
 (fun i=>instantiate_shift_term _ _)(fun i=>instantiate_shift_term _ _)).
Qed.

Lemma subject_at G X Z P w a t b l u m W g h (eq:derives G(Eq t b))(old:derives G(reg X Z P w a t l u m W g h)):
 derives G(reg X Z P w a b l u m W g h).
Proof.
 pose(cast:=eq_subst G t b(reg(rx S X)(rn S Z)(rp S P)(ren S w)(ren S a)(Var 0)(rn S l)(rn S u)(rn S m)(rn S W)(rn S g)(rn S h))eq).
 rewrite !reg_inst in cast;exact(cast old).
Qed.

Lemma key_equal G n t l u a (et:derives G(Eq t u))(el:derives G(Eq l a)):derives G(Eq(key n t l)(key n u a)).
Proof. unfold key;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;assumption]. Qed.
End ArithmeticDevelopedRegisteredSubject.
Print Assumptions ArithmeticDevelopedRegisteredSubject.subject_at.
