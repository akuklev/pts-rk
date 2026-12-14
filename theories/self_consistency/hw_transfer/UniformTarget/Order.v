(** Visser, "Why the Theory R is Special", section 4 defines x <= y
    by the existence of z with z+x=y.  Test literal substitution into
    the project's functional R, whose order symbol is primitive. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax
  DirectRFunctionalCountermodel.
From Robinson Require Import FiniteFold.
Import ListNotations FirstOrder FunctionalSyntax.

Definition difference {n} (x y : term n) : formula n :=
  existential (equal (addition (variable fzero) (trename fsucc x)) (trename fsucc y)).

Theorem literal_order_fails :
  ~ @derives 0 [] (implication (difference (numeral 1) zero) (less_equal (numeral 1) zero)).
Proof.
  intro d.
  pose proof (FunctionalCountermodel.soundness [] _ d (fun i : Fin 0 => match i with end)
    (fun B H => False_rect _ H)) as h.
  assert (w : FunctionalCountermodel.holds (difference (numeral 1) zero)
    (fun i : Fin 0 => match i with end)).
  { intros all_false. exact (all_false None eq_refl). }
  specialize (h w). change (1 <= 0) in h. lia.
Qed.

(** The bounded-witness axiom R9 is provable on every numeral-bounded
    interval of the primitive order.  Here x remains an arbitrary term. *)
Definition bounded_difference {n} (x y : term n) : formula n :=
  existential (conjunction (less_equal (variable fzero) (trename fsucc y))
    (equal (addition (variable fzero) (trename fsucc x)) (trename fsucc y))).

Lemma difference_intro {n} G (x y z : term n) :
  derives G (less_equal z y) -> derives G (equal (addition z x) y) ->
  derives G (bounded_difference x y).
Proof.
  intros le eq. eapply existential_intro with (t := z).
  unfold instantiate. cbn [fsubst tsubst fin_match].
  rewrite !instance_shift_term. now apply conjunction_intro.
Qed.

Theorem numeral_interval {n} G (x : term n) k :
  derives G (less_equal x (numeral k)) -> derives G (bounded_difference x (numeral k)).
Proof.
  intro paid. apply (bound_cases G k x); [exact paid|]. intros i hi.
  apply (difference_intro _ _ _ (numeral (k-i))); [apply numeral_order; lia|].
  pose (body := @equal (S n) (addition (numeral (k-i)) (variable fzero)) (numeral k)).
  replace (equal (addition (numeral (k-i)) x) (numeral k)) with (instantiate body x)
    by (unfold instantiate, body; cbn [fsubst tsubst fin_match]; now rewrite !subst_numeral).
  eapply equality_replace; [apply eq_sym_rule, here_rule|].
  unfold instantiate, body. cbn [fsubst tsubst fin_match]. rewrite !subst_numeral.
  replace (equal (addition (numeral (k-i)) (numeral i)) (numeral k))
    with (@equal n (addition (numeral (k-i)) (numeral i)) (numeral ((k-i)+i))) by
    (replace (k-i+i) with k by lia; reflexivity).
  apply theory, ax_add.
Qed.

Print Assumptions literal_order_fails.
Print Assumptions numeral_interval.
