(** Recover the same source class at any supported carrier. Induction is
    on the old physical key. Its only recursive request is at slot five. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptRetainedDomain Require Domain Program Construct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Definition claim M N c:=Imp(Domain.good M c)(Imp(Le c N)(Domain.good N c)).
Definition property M N:=claim(sh M)(sh N)(Var 0).
Definition prior M N c:=ArithmeticInductionSyntax.before(property M N)c.
Lemma instance M N c:inst c(property M N)=claim M N c.
Proof. unfold inst,property,claim;cbn [subst_formula];rewrite !Domain.good_sub,!ArithmeticEquality.instantiate_shift_term;reflexivity. Qed.
Lemma property_ren M N f:rename_formula(lift_rename f)(property M N)=property(rn f M)(rn f N).
Proof. unfold property,claim;cbn [rename_formula];rewrite !Domain.good_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma prior_ren M N c f:rename_formula f(prior M N c)=prior(rn f M)(rn f N)(rn f c).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,property_ren;reflexivity. Qed.
Lemma step G M N c (past:derives G(prior M N c))(ok:derives G(Domain.good M c))
 (fit:derives G(Le c N)):derives G(Domain.good N c).
Proof.
 eapply(Construct.cases _ _ _ _ ok);intros kind J f mv v same rec.
 rewrite Domain.good_ren.
 assert(cost:derives J(Le(Program.key kind v)(rn f N))).
 { eapply left_equality;[apply ArithmeticEquality.symmetry;exact same|exact(mv _ fit)]. }
 eapply Domain.transport;[exact same|apply Construct.introduce;[exact cost|]].
 destruct kind;try exact tt. unfold Construct.live in *.
 pose(strict:=GradeInduction.child_code J CAbstraction(Program.fields Program.abstraction v)5 ltac:(cbn;lia)).
 pose proof(mv _ past)as past';rewrite prior_ren in past'.
 pose proof(ArithmeticPrefixRules.use_row J _ _ (v 5) past' (right_equality _ _ _ _ same strict))as ih.
 rewrite instance in ih.
 eapply imp_elim;[eapply imp_elim;[exact ih|exact rec]|].
 eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _ strict)|exact cost].
Qed.
Theorem resize G M N c (ok:derives G(Domain.good M c))(fit:derives G(Le c N)):
 derives G(Domain.good N c).
Proof.
 assert(all:derives G(All(property M N))).
 { apply ArithmeticStrongInduction.course_of_values;[apply bounded_imp;[apply Domain.small|apply bounded_imp;[constructor|apply Domain.small]]|].
   apply all_intro,imp_intro,imp_intro,imp_intro.
   apply(step _ (sh M)(sh N)(Var 0));[|apply under,here|apply here].
   do 2 apply under.
   unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite property_ren.
   apply here. }
 pose proof(all_elim _ _ c all)as at_c;rewrite instance in at_c.
 exact(imp_elim _ _ _ (imp_elim _ _ _ at_c ok)fit).
Qed.
Theorem canonical G M c (ok:derives G(Domain.good M c)):derives G(Domain.good c c).
Proof. exact(resize _ _ _ _ ok (reflexive _ _)). Qed.
Theorem enlarge G c M (fit:derives G(Le c M))(ok:derives G(Domain.good c c)):derives G(Domain.good M c).
Proof. exact(resize _ _ _ _ ok fit). Qed.
Theorem exact_carrier G M c:derives G(Iff(Domain.good M c)(And(Le c M)(Domain.good c c))).
Proof.
 apply and_intro.
 - apply imp_intro,and_intro;[apply Domain.size,here|eapply canonical;apply here].
 - apply imp_intro;eapply enlarge;[eapply and_left;apply here|eapply and_right;apply here].
Qed.
Print Assumptions resize.
Print Assumptions exact_carrier.
