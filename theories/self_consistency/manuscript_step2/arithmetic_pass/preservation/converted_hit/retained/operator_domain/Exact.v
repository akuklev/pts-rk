(** Source endpoints are independent of the comparison carrier and unique
    even when their positive witnesses were produced by unrelated tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptRetainedOperator Require Ends Grammar.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition facts N c k l:=And(Imp(Le c N)(Ends.at_ N c k))(Imp(Ends.at_ N c l)(Eq k l)).
Definition claim M N k l c:=Imp(Ends.at_ M c k)(facts N c k l).
Definition property M N k l:=claim(sh M)(sh N)(sh k)(sh l)(Var 0).
Definition prior M N k l c:=ArithmeticInductionSyntax.before(property M N k l)c.
Lemma instance M N k l c:inst c(property M N k l)=claim M N k l c.
Proof. unfold inst,property,claim,facts;cbn [subst_formula];rewrite !Ends.at_sub,!ArithmeticEquality.instantiate_shift_term;reflexivity. Qed.
Lemma property_ren M N k l f:rename_formula(lift_rename f)(property M N k l)=property(rn f M)(rn f N)(rn f k)(rn f l).
Proof. unfold property,claim,facts;cbn [rename_formula];rewrite !Ends.at_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren M N k l c f:rename_formula f(prior M N k l c)=prior(rn f M)(rn f N)(rn f k)(rn f l)(rn f c).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,property_ren;reflexivity. Qed.
Lemma step G M N k l c (past:derives G(prior M N k l c))(old:derives G(Ends.at_ M c k)):derives G(facts N c k l).
Proof.
 eapply(Ends.cases _ _ _ _ _ old);intros kind J f mv v same tip rec.
 unfold facts;cbn [rename_formula];rewrite !Ends.at_ren.
 destruct kind.
 - apply and_intro;apply imp_intro.
   + eapply Ends.transport;[apply under;exact same|apply under;exact tip|].
     apply Ends.lambda_intro. eapply left_equality;[apply ArithmeticEquality.symmetry,under;exact same|apply here].
   + eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.symmetry,under;exact tip|].
     eapply Ends.abstraction;eapply Ends.on_key;[apply under;exact same|apply here].
 - pose(strict:=GradeInduction.child_code J CConversion(Grammar.fields Grammar.converted v)2 ltac:(cbn;lia)).
   pose proof(mv _ past)as past';rewrite prior_ren in past'.
   pose proof(ArithmeticPrefixRules.use_row J _ _ (v 2) past' (right_equality _ _ _ _ same strict))as ih.
   rewrite instance in ih.
   pose(cl:=Ends.transport _ _ _ _ _ _ (eq_reflexivity _ _)tip rec).
   pose(answer:=imp_elim _ _ _ ih cl).
   apply and_intro;apply imp_intro.
   + assert(parent:derives (Le(rn f c)(rn f N)::J)(Le(Grammar.key Grammar.converted v)(rn f N))).
     { eapply left_equality;[apply ArithmeticEquality.symmetry,under;exact same|apply here]. }
     eapply Ends.transport;[apply under;exact same|apply eq_reflexivity|].
     apply Ends.conv_intro;[exact parent|]. eapply imp_elim;[apply under;exact(and_left _ _ _ answer)|].
     eapply transitive;[apply under;exact(ArithmeticCallBounds.forget_successor _ _ _ strict)|exact parent].
   + eapply imp_elim;[apply under;exact(and_right _ _ _ answer)|].
     eapply Ends.conversion;eapply Ends.on_key;[apply under;exact same|apply here].
Qed.
Lemma both G M N c k l (old:derives G(Ends.at_ M c k)):derives G(facts N c k l).
Proof.
 assert(all:derives G(All(property M N k l))).
 { apply ArithmeticStrongInduction.course_of_values.
   - unfold property,claim,facts. repeat first [apply Ends.small|apply bounded_imp|apply bounded_and|apply bounded_le|apply bounded_eq].
   - apply all_intro,imp_intro,imp_intro.
     apply(step _ (sh M)(sh N)(sh k)(sh l)(Var 0));[apply under|apply here].
     unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite property_ren.
     apply here. }
 pose proof(all_elim _ _ c all)as at_c;rewrite instance in at_c.
 exact(imp_elim _ _ _ at_c old).
Qed.
Theorem resize G M N c k (old:derives G(Ends.at_ M c k))(fit:derives G(Le c N)):derives G(Ends.at_ N c k).
Proof. exact(imp_elim _ _ _(and_left _ _ _(both G M N c k k old))fit). Qed.
Theorem unique G M N c k l (old:derives G(Ends.at_ M c k))(other:derives G(Ends.at_ N c l)):derives G(Eq k l).
Proof. exact(imp_elim _ _ _(and_right _ _ _(both G M N c k l old))other). Qed.
Theorem from_any G M c k (old:derives G(Ends.at_ M c k)):derives G(Ends.at_ c c k).
Proof. exact(resize _ _ _ _ _ old(reflexive _ _)). Qed.
Theorem at_small G M c k (old:derives G(Ends.at_ M c k)):derives G(Le k c).
Proof. exact(Ends.tip_size _ _ _ _(from_any _ _ _ _ old)). Qed.
Print Assumptions resize.
Print Assumptions unique.
Print Assumptions at_small.
