(** Primitive-order R can implement the additive presentation of R0 used
    before Visser's R* interpretation. Clip a rogue sum to its right input. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
Import ListNotations FirstOrder FunctionalSyntax.

Definition graph {n} (l r y : term n) :=
  disjunction (conjunction (less_equal r y) (equal (addition l r) y))
              (conjunction (neg (less_equal r (addition l r))) (equal r y)).
Definition sum_order {n} (x y : term n) :=
  existential (graph (variable fzero) (trename fsucc x) (trename fsucc y)).

Local Lemma split_guard {n} G (P C : formula n) :
  derives (P::G) C -> derives (neg P::G) C -> derives G C.
Proof.
  intros L R. apply classical, implication_intro.
  eapply implication_elim; [apply here_rule|].
  eapply implication_elim; [apply under, implication_intro; exact R|].
  apply implication_intro. eapply implication_elim; [apply under, here_rule|].
    eapply weakening; [exact L|]. intros x [<-|H]; [now left|right; now right].
Qed.

Local Lemma replace_bound {n} G (l a b : term n) :
  derives G (equal a b) -> derives G (less_equal l a) -> derives G (less_equal l b).
Proof.
  intros eq bound. pose (P := less_equal (trename fsucc l) (variable fzero)).
  pose proof (equality_replace n G P a b eq) as change.
  unfold P, instantiate in change. cbn in change. rewrite !instance_shift_term in change. exact (change bound).
Qed.

Local Lemma common_value {n} G (l x y : term n) :
  derives G (equal l x) -> derives G (equal l y) -> derives G (equal x y).
Proof.
  intros xval yval. pose (P := equal (variable fzero) (trename fsucc y)).
  pose proof (equality_replace n G P l x xval) as change.
  unfold P, instantiate in change. cbn in change. rewrite !instance_shift_term in change. exact (change yval).
Qed.

Theorem ground {n} G i j : @derives n G (graph (numeral i) (numeral j) (numeral (i+j))).
Proof.
  apply disjunction_left, conjunction_intro.
  - apply numeral_order; lia.
  - apply theory, ax_add.
Qed.

Theorem total {n} G (l r : term n) :
  derives G (existential (graph (trename fsucc l) (trename fsucc r) (variable fzero))).
Proof.
  apply (split_guard G (less_equal r (addition l r))).
  - apply (existential_intro _ _ _ (addition l r)).
    unfold graph, instantiate; cbn; rewrite !instance_shift_term.
    apply disjunction_left, conjunction_intro; [apply here_rule|apply equality_refl].
  - apply (existential_intro _ _ _ r).
    unfold graph, instantiate; cbn; rewrite !instance_shift_term.
    apply disjunction_right, conjunction_intro; [apply here_rule|apply equality_refl].
Qed.

Local Lemma value {n} G (l r y : term n) :
  derives G (graph l r y) ->
  (derives G (less_equal r (addition l r)) -> derives G (equal (addition l r) y)) /\
  (derives G (neg (less_equal r (addition l r))) -> derives G (equal r y)).
Proof.
  intro row. split. all: intro choice; eapply disjunction_elim; [exact row| |].
  - eapply conjunction_right; apply here_rule.
  - apply source_ex_falso. eapply implication_elim;
      [eapply conjunction_left; apply here_rule|apply under; exact choice].
  - apply source_ex_falso. eapply implication_elim; [apply under; exact choice|].
    eapply replace_bound; [apply eq_sym_rule; eapply conjunction_right; apply here_rule|eapply conjunction_left; apply here_rule].
  - eapply conjunction_right; apply here_rule.
Qed.

Theorem functional {n} G (l r x y : term n) :
  derives G (graph l r x) -> derives G (graph l r y) -> derives G (equal x y).
Proof.
  intros xval yval. apply (split_guard G (less_equal r (addition l r))).
  - eapply common_value; [apply (proj1 (value _ _ _ _ (under _ _ _ xval)))|
                         apply (proj1 (value _ _ _ _ (under _ _ _ yval)))]; apply here_rule.
  - eapply common_value; [apply (proj2 (value _ _ _ _ (under _ _ _ xval)))|
                         apply (proj2 (value _ _ _ _ (under _ _ _ yval)))]; apply here_rule.
Qed.

Local Lemma at_numeral {n} G (l x : term n) b :
  derives G (graph l x (numeral b)) -> derives G (less_equal x (numeral b)).
Proof.
  intro row. eapply disjunction_elim; [exact row|eapply conjunction_left; apply here_rule|].
  pose (P := @less_equal (S n) (variable fzero) (numeral b)).
  replace (less_equal x (numeral b)) with (instantiate P x) by
    (unfold P, instantiate; cbn; now rewrite subst_numeral).
  eapply equality_replace with (t := numeral b).
  - apply eq_sym_rule; eapply conjunction_right; apply here_rule.
  - unfold P, instantiate; cbn; rewrite subst_numeral. apply numeral_order; lia.
Qed.

Local Lemma sum_bound {n} G (x : term n) b :
  derives G (sum_order x (numeral b)) -> derives G (less_equal x (numeral b)).
Proof.
  intro H. eapply existential_elim; [exact H|].
  cbn [frename]; rewrite rename_numeral. apply (at_numeral _ (variable fzero)).
  apply here_rule.
Qed.

Theorem translated_R5 b : @derives 0 [] (universal (implication
  (sum_order (variable fzero) (numeral b))
  (choices (variable fzero) (seq 0 (S b))))).
Proof.
  apply universal_intro, implication_intro.
  match goal with |- derives ?G _ =>
    pose proof (universal_elim 1 G _ (@variable 1 fzero) (theory _ G _ (ax_bound b))) as ax
  end.
  unfold instantiate in ax.
  match type of ax with derives ?G _ => change (derives G (implication (less_equal (variable fzero) (tsubst (fin_match (variable fzero) variable) (numeral b)))
    (fsubst (fin_match (variable fzero) variable) (choices (variable fzero) (seq 0 (S b)))))) in ax end.
  rewrite subst_numeral, subst_choices in ax.
  eapply implication_elim; [exact ax|]. apply sum_bound, here_rule.
Qed.

Print Assumptions ground.
Print Assumptions total.
Print Assumptions functional.
Print Assumptions translated_R5.
