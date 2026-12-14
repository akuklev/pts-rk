(** The grade projection of a supplied six-rule left spine, read from its
    inert leaf towards the root. A conversion copies the declared grade.
    An application consumes a callee at max(S a,b). Encode these two edges
    in ordinary bounded EA table digits; conversion has flag 0 and
    application has flag 1. The projection forgets subject and classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticDomainDeductions ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
  ArithmeticDigitCertificates ArithmeticDigitUniqueness ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticMaximumFunctionality ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
  ArithmeticInductionSyntax.ArithmeticInductionSyntax.

Local Abbreviation sh := shift_term.
Local Abbreviation one := (Succ Zero).

Definition copy_fields T F w i r :=
  And (digitF T w i r) (And (digitF T w (Succ i) r) (digitF F w i Zero)).
Definition call_fields T F w i r :=
  And (digitF T w i r) (And (Le one r) (digitF F w i one)).
Definition edge T F w i :=
  Or (BEx T (copy_fields (sh T) (sh F) (sh w) (sh i) (Var 0)))
     (BEx T (call_fields (sh T) (sh F) (sh w) (sh i) (Var 0))).
Definition row T F w := edge (sh T) (sh F) (sh w) (Var 0).
Definition history T F w k := before (row T F w) k.

Lemma edge_bounded T F w i : bounded (edge T F w i).
Proof.
  unfold edge, copy_fields, call_fields; apply bounded_or; apply bounded_ex;
    repeat first [apply digit_bounded | apply bounded_and | constructor].
Qed.

Lemma digit_inst T w i r x :
  inst x (digitF (sh T) (sh w) (sh i) (Var r)) =
  digitF T w i (replace_zero x r).
Proof. unfold inst; rewrite bounded_digit_subst, !instantiate_shift_term; reflexivity. Qed.

Lemma same_digit G T w i x y : derives G (digitF T w i x) ->
  derives G (digitF T w i y) -> derives G (Eq x y).
Proof. intros H K; eapply ArithmeticDigitUniqueness.unique;
  apply ArithmeticDigitCertificates.forget_bounds; eassumption. Qed.

Lemma digit_change G T w i x y : derives G (Eq x y) ->
  derives G (digitF T w i x) -> derives G (digitF T w i y).
Proof.
  pose proof (eq_subst G x y (digitF (sh T) (sh w) (sh i) (Var 0))) as H.
  rewrite !digit_inst in H; exact H.
Qed.

Lemma digit_bound G T w i x (h : derives G (digitF T w i x)) : derives G (Le x T).
Proof.
  eapply and_right; apply ArithmeticDigitCertificates.bounded_certificate,
    ArithmeticDigitCertificates.forget_bounds, h.
Qed.

Local Ltac instantiate_fields :=
  unfold inst, copy_fields, call_fields; cbn [subst_formula];
  rewrite !bounded_digit_subst; cbn [subst_term replace_zero];
  rewrite !instantiate_shift_term.

Lemma copy_edge G T F w i r : derives G (digitF T w i r) ->
  derives G (digitF T w (Succ i) r) -> derives G (digitF F w i Zero) ->
  derives G (edge T F w i).
Proof.
  intros C N tag; apply or_left, (ex_intro _ _ r), and_intro.
  - change (derives G (Le r (subst_term (replace_zero r) (sh T)))).
    rewrite instantiate_shift_term; exact (digit_bound _ _ _ _ _ C).
  - instantiate_fields; apply and_intro; [exact C|apply and_intro; assumption].
Qed.

Lemma application_edge G T F w i r a b W R h :
  derives G (ArithmeticCheckerFacts.model W R h) ->
  derives G (ArithmeticCheckerFacts.fact R h ArithmeticCheckerProgram.Maximum [Succ a;b;r]) ->
  derives G (digitF T w i r) -> derives G (digitF F w i one) ->
  derives G (edge T F w i).
Proof.
  intros M max C tag; apply or_right, (ex_intro _ _ r), and_intro.
  - change (derives G (Le r (subst_term (replace_zero r) (sh T)))).
    rewrite instantiate_shift_term; exact (digit_bound _ _ _ _ _ C).
  - instantiate_fields; apply and_intro; [exact C|apply and_intro; [|exact tag]].
    eapply transitive; [apply ArithmeticSuccessorDeductions.successor_monotone, zero|].
    eapply and_left; exact (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ M max).
Qed.

Lemma zero_edge G T F w i (E : derives G (edge T F w i))
  (Z : derives G (digitF T w i Zero)) :
  derives G (And (digitF T w (Succ i) Zero) (digitF F w i Zero)).
Proof.
  pose proof (renaming _ _ S Z) as shifted; rewrite bounded_digit_rename in shifted.
  eapply or_elim; [exact E| |]; eapply ex_elim; [apply here| |apply here|].
  - match goal with |- derives (?p :: ?C) _ => pose proof (and_right _ _ _ (here C p)) as fields end.
    unfold shift_formula; cbn [rename_formula]; rewrite !bounded_digit_rename.
    apply and_intro.
    + eapply digit_change; [eapply same_digit; [eapply and_left; exact fields|do 2 apply under; exact shifted]|].
      eapply and_left; eapply and_right; exact fields.
    + eapply and_right; eapply and_right; exact fields.
  - match goal with |- derives (?p :: ?C) _ => pose proof (and_right _ _ _ (here C p)) as fields end.
    apply false_elim; eapply imp_elim; [apply ArithmeticDiscreteOrder.successor_impossible|].
    eapply right_equality; [eapply same_digit; [eapply and_left; exact fields|do 2 apply under; exact shifted]|].
    eapply and_left; eapply and_right; exact fields.
Qed.

Definition invariant T w k :=
  Imp (Le (Var 0) (sh k)) (digitF (sh T) (sh w) (Var 0) Zero).

Lemma zero_grades G T F w k (H : derives G (history T F w k))
  (Z : derives G (digitF T w Zero Zero)) : derives G (All (invariant T w k)).
Proof.
  pose proof (ArithmeticDomainDeductions.fresh_all G _ H) as edges.
  apply induct.
  - apply bounded_imp; [constructor|apply digit_bounded].
  - unfold invariant, inst; cbn [subst_formula subst_term]; rewrite bounded_digit_subst.
    rewrite !instantiate_shift_term; apply imp_intro, under; exact Z.
  - apply all_intro, imp_intro. unfold invariant; cbn [subst_formula subst_term].
    rewrite bounded_digit_subst; cbn [subst_term next_subst]; rewrite !next_shift.
    apply imp_intro.
    match goal with |- derives ?C _ =>
      assert (bound : derives C (Le (Var 0) (sh k)))
        by (eapply transitive; [apply successor_right, reflexive|apply here]);
      assert (local : derives C (row T F w))
        by (eapply imp_elim; [eapply imp_elim; [do 2 apply under; exact edges|exact bound]|apply here])
    end.
    eapply and_left; eapply zero_edge; [exact local|].
    eapply imp_elim; [apply under, here|exact bound].
Qed.

Definition flag_row F w := digitF (sh F) (sh w) (Var 0) Zero.

Theorem zero_spine G T F w k (H : derives G (history T F w k))
  (Z : derives G (digitF T w Zero Zero)) :
  derives G (And (digitF T w k Zero) (before (flag_row F w) k)).
Proof.
  pose proof (zero_grades _ _ _ _ _ H Z) as all_zero.
  apply and_intro.
  - pose proof (all_elim _ _ k all_zero) as last.
    unfold invariant, inst in last; cbn [subst_formula subst_term] in last.
    rewrite bounded_digit_subst, !instantiate_shift_term in last.
    eapply imp_elim; [exact last|apply reflexive].
  - pose proof (ArithmeticDomainDeductions.fresh_all _ _ H) as edges.
    pose proof (ArithmeticDomainDeductions.fresh_all _ _ all_zero) as grades.
    apply all_intro, imp_intro, imp_intro. eapply and_right; eapply zero_edge.
    + eapply imp_elim; [eapply imp_elim; [do 2 apply under; exact edges|apply under, here]|apply here].
    + eapply imp_elim; [do 2 apply under; exact grades|apply under, here].
Qed.

Corollary no_application G T F w k i (H : derives G (history T F w k))
  (Z : derives G (digitF T w Zero Zero)) (in_range : derives G (Le (Succ i) k))
  (call : derives G (digitF F w i one)) : derives G Bot.
Proof.
  pose proof (ArithmeticPrefixRules.use_row G (flag_row F w) k i
    (and_right _ _ _ (zero_spine _ _ _ _ _ H Z)) in_range) as copy.
  unfold flag_row, inst in copy; rewrite bounded_digit_subst, !instantiate_shift_term in copy.
  eapply imp_elim; [apply arithmetic, successor_nonzero|eapply same_digit; [exact call|exact copy]].
Qed.

Definition sentence := All (All (All (All
  (Imp (history (Var 3) (Var 2) (Var 1) (Var 0))
    (Imp (digitF (Var 3) (Var 1) Zero Zero)
      (And (digitF (Var 3) (Var 1) (Var 0) Zero)
           (before (flag_row (Var 2) (Var 1)) (Var 0)))))))).

Theorem universal : derives [] sentence.
Proof.
  do 4 apply all_intro; do 2 apply imp_intro.
  eapply zero_spine; [apply under, here|apply here].
Qed.

Print Assumptions application_edge.
Print Assumptions zero_grades.
Print Assumptions no_application.
Print Assumptions universal.
