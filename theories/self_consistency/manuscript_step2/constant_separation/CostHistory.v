(** Bounded induction on a supplied digit table of observation costs. The
    row law reads the actual two consecutive digits and compares their prices. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticDomainDeductions ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
  ArithmeticDigitTotality ArithmeticDigitCertificates ArithmeticDigitUniqueness
  ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticFormulaActions ArithmeticDigitSubstitution.
From PTSrk.FiniteObservations Require Import ArithmeticEnvelope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
  ArithmeticInductionSyntax.ArithmeticInductionSyntax.

Local Abbreviation sh := shift_term.
Local Abbreviation one := (Succ Zero).
Definition amount scaled x := if scaled : bool then scale x else x.
Definition limit scaled T w i cap := BAll T
  (Imp (digitF (sh T) (sh w) (sh i) (Var 0)) (Le (amount scaled (Var 0)) (sh cap))).
Definition edge T w i := BAll T
  (Imp (digitF (sh T) (sh w) (sh i) (Var 0))
       (limit false (sh T) (sh w) (Succ (sh i)) (price (Var 0)))).
Definition history T w n := before (edge (sh T) (sh w) (Var 0)) n.

Lemma limit_rename b T w i cap f : rename_formula f (limit b T w i cap) =
  limit b (rename_term f T) (rename_term f w) (rename_term f i) (rename_term f cap).
Proof.
  destruct b; unfold limit, BAll; cbn [rename_formula]; rewrite bounded_digit_rename;
    cbn [rename_term]; rewrite !ArithmeticFormulaActions.rename_shift; reflexivity.
Qed.
Lemma limit_subst b T w i cap s : subst_formula s (limit b T w i cap) =
  limit b (subst_term s T) (subst_term s w) (subst_term s i) (subst_term s cap).
Proof.
  destruct b; unfold limit, BAll; cbn [subst_formula]; rewrite bounded_digit_subst;
    cbn [subst_term]; rewrite !ArithmeticDigitSubstitution.lift_shift; reflexivity.
Qed.
Lemma edge_rename T w i f : rename_formula f (edge T w i) =
  edge (rename_term f T) (rename_term f w) (rename_term f i).
Proof.
  unfold edge,BAll; cbn [rename_formula]; rewrite bounded_digit_rename,limit_rename;
    cbn [rename_term]; rewrite !ArithmeticFormulaActions.rename_shift; reflexivity.
Qed.
Lemma limit_bounded b T w i cap : bounded (limit b T w i cap).
Proof. apply bounded_all,bounded_imp; [apply digit_bounded|constructor]. Qed.

Definition digit_bound G T w i x (D : derives G (digitF T w i x)) : derives G (Le x T).
Proof.
  eapply and_right; apply ArithmeticDigitCertificates.bounded_certificate,
    ArithmeticDigitCertificates.forget_bounds,D.
Defined.
Definition read_limit G b T w i cap x (H : derives G (limit b T w i cap))
  (D : derives G (digitF T w i x)) : derives G (Le (amount b x) cap).
Proof.
  pose proof (all_elim _ _ x H) as At; unfold inst in At; cbn [subst_formula] in At.
  rewrite bounded_digit_subst in At; cbn [subst_term replace_zero] in At.
  rewrite !instantiate_shift_term in At.
  destruct b. all: eapply imp_elim; [eapply imp_elim; [exact At|eapply digit_bound; exact D]|exact D].
Defined.
Definition read_edge G T w i x (H : derives G (edge T w i))
  (D : derives G (digitF T w i x)) : derives G (limit false T w (Succ i) (price x)).
Proof.
  pose proof (all_elim _ _ x H) as At; unfold inst in At; cbn [subst_formula] in At.
  rewrite bounded_digit_subst,limit_subst in At; cbn [subst_term replace_zero] in At.
  rewrite !instantiate_shift_term in At.
  eapply imp_elim; [eapply imp_elim; [exact At|eapply digit_bound; exact D]|exact D].
Defined.

Lemma initial G T w (D : derives G (digitF T w Zero one)) :
  derives G (limit true T w Zero (envelope Zero)).
Proof.
  pose proof (renaming _ _ S D) as Init; rewrite bounded_digit_rename in Init.
  apply all_intro,imp_intro,imp_intro.
  eapply left_equality; [apply multiplication_right|apply start].
  eapply ArithmeticDigitUniqueness.unique; apply ArithmeticDigitCertificates.forget_bounds;
    [do 2 apply under; exact Init|apply here].
Qed.

Lemma next G T w i (H : derives G (limit true T w i (envelope i)))
  (R : derives G (edge T w i)) : derives G (limit true T w (Succ i) (envelope (Succ i))).
Proof.
  pose proof (renaming _ _ S H) as Hold; rewrite limit_rename in Hold.
  pose proof (renaming _ _ S R) as Row; rewrite edge_rename in Row.
  eapply ex_elim; [apply ArithmeticDigitTotality.total with (T:=T) (b:=w) (i:=i)|].
  unfold shift_formula; rewrite limit_rename.
  match goal with |- derives (?a::?C) _ =>
    pose proof (and_right _ _ _ (here C a)) as D end.
  pose proof (read_limit _ true _ _ _ _ _ (under _ _ _ Hold) D) as Old.
  pose proof (read_edge _ _ _ _ _ (under _ _ _ Row) D) as Nxt.
  pose proof (renaming _ _ S Old) as O.
  pose proof (renaming _ _ S Nxt) as N; rewrite limit_rename in N.
  apply all_intro,imp_intro,imp_intro.
  eapply advance; [do 2 apply under; exact O|].
  eapply (read_limit _ false); [do 2 apply under; exact N|apply here].
Qed.

Definition invariant T w n := Imp (Le (Var 0) (sh n))
  (limit true (sh T) (sh w) (Var 0) (envelope (Var 0))).

Theorem history_bounds G T w n (Z : derives G (digitF T w Zero one))
  (H : derives G (history T w n)) : derives G (All (invariant T w n)).
Proof.
  pose proof (fresh_all G _ H) as rows.
  apply induct.
  - apply bounded_imp; [constructor|apply limit_bounded].
  - unfold invariant, inst; cbn [subst_formula]; rewrite limit_subst.
    cbn [subst_term replace_zero]; rewrite !instantiate_shift_term.
    apply imp_intro,under,initial,Z.
  - apply all_intro,imp_intro; unfold invariant; cbn [subst_formula]; rewrite limit_subst.
    cbn [subst_term next_subst]; rewrite !next_shift; apply imp_intro.
    match goal with |- derives ?C _ =>
      assert (in_range : derives C (Le (Var 0) (sh n)))
        by (eapply transitive; [apply successor_right,reflexive|apply here]) end.
    eapply next.
    + eapply imp_elim; [apply under,here|exact in_range].
    + eapply imp_elim; [eapply imp_elim; [do 2 apply under; exact rows|exact in_range]|apply here].
Qed.

Definition matrix T w n x := Imp (digitF T w Zero one) (Imp (history T w n)
  (Imp (digitF T w n x) (Le (scale x) (envelope n)))).
Definition sentence := All (All (All (All (matrix (Var 3) (Var 2) (Var 1) (Var 0))))).
Theorem universal : derives [] sentence.
Proof.
  do 4 apply all_intro; unfold matrix; do 3 apply imp_intro.
  match goal with |- derives ?G _ =>
    pose proof (history_bounds G (Var 3) (Var 2) (Var 1)
      ltac:(do 2 apply under; apply here) ltac:(apply under,here)) as full end.
  pose proof (all_elim _ _ (Var 1) full) as last.
  unfold inst,invariant in last; cbn [subst_formula] in last; rewrite limit_subst in last.
  cbn [subst_term replace_zero] in last; rewrite !instantiate_shift_term in last.
  eapply (read_limit _ true); [eapply imp_elim; [exact last|apply reflexive]|apply here].
Qed.

Print Assumptions universal.
