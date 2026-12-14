(** Finite case analysis in the project's classical functional R source calculus. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Pi1Limits Require GroundEmitRules.
Import ListNotations FirstOrder FunctionalSyntax GroundEmitRules.

Lemma under {n} Γ (A B : formula n) : derives Γ A -> derives (B :: Γ) A.
Proof. intros H; eapply weakening; [exact H|intros; now right]. Defined.

Lemma here_rule {n} Γ (A : formula n) : derives (A :: Γ) A.
Proof. apply hypothesis; now left. Defined.

Lemma eq_sym_rule {n} Γ (t u : term n) : derives Γ (equal t u) -> derives Γ (equal u t).
Proof.
  intro H. pose (A := equal (variable fzero) (trename fsucc t)).
  replace (equal u t) with (instantiate A u) by
    (unfold A, instantiate; cbn; now rewrite instance_shift_term).
  eapply equality_replace; [exact H|].
  unfold A, instantiate; cbn; rewrite instance_shift_term; apply equality_refl.
Defined.

(** The spine of the list determines which branch is constructed. *)
Lemma map_cases {X n} G (F : X -> formula n) xs B :
  derives G (flat_disjunction (map F xs)) ->
  (forall i, In i xs -> derives (F i :: G) B) -> derives G B.
Proof.
  intros h branches. apply classical, implication_intro.
  assert (fold : forall ys, derives (neg B :: G) (flat_disjunction (map F ys)) ->
     (forall i, In i ys -> derives (F i :: G) B) -> derives (neg B :: G) falsity).
  { induction ys as [|i ys ih]; intros head tails; [exact head|].
    apply ih.
    - eapply implication_elim; [exact head|]. apply implication_intro.
      eapply implication_elim; [apply under, here_rule|].
      eapply weakening; [apply (tails i); now left|].
      intros C [<-|hc]; [now left|right; now right].
    - intros j member; apply tails; now right. }
  apply (fold xs); [now apply under|exact branches].
Defined.

Theorem list_cases {n} G (t : term n) xs B :
  derives G (choices t xs) ->
  (forall i, In i xs -> derives (equal t (numeral i) :: G) B) -> derives G B.
Proof. exact (map_cases G (fun i => equal t (numeral i)) xs B). Defined.

Theorem bound_cases {n} Γ b (t : term n) B :
  derives Γ (less_equal t (numeral b)) ->
  (forall i, i <= b -> derives (equal t (numeral i) :: Γ) B) -> derives Γ B.
Proof.
  intros H F; apply (list_cases Γ t (seq 0 (S b)) B).
  - pose proof (universal_elim n Γ _ t (theory n Γ _ (ax_bound b))) as R4.
    unfold instantiate in R4; change (derives Γ (implication
      (less_equal t (tsubst (fin_match t variable) (numeral b)))
      (fsubst (fin_match t variable) (choices (variable fzero) (seq 0 (S b)))))) in R4.
    rewrite subst_numeral, subst_choices in R4. exact (implication_elim _ _ _ _ R4 H).
  - intros i Hi; apply F; apply in_seq in Hi; lia.
Defined.

Theorem bound_instance {n} Γ b (t : term n) (A : formula (S n)) :
  derives Γ (less_equal t (numeral b)) ->
  (forall i, i <= b -> derives Γ (instantiate A (numeral i))) ->
  derives Γ (instantiate A t).
Proof.
  intros H F; apply (bound_cases Γ b t); [exact H|].
  intros i Hi; eapply equality_replace; [apply eq_sym_rule, here_rule|].
  apply under, F; exact Hi.
Defined.

Lemma above_bound {n} Γ i b : b < i -> @derives n Γ (neg (less_equal (numeral i) (numeral b))).
Proof.
  intros Hib; apply implication_intro; eapply bound_cases; [apply here_rule|].
  intros j Hj; apply (implication_elim _ _ (equal (numeral i) (numeral j))); [apply theory, ax_neq; lia|apply here_rule].
Defined.

Theorem numeral_order {n} Γ i b : i <= b -> @derives n Γ (less_equal (numeral i) (numeral b)).
Proof.
  intros Hib. pose proof (universal_elim n Γ _ (numeral i) (theory n Γ _ (ax_compare b))) as R5.
  unfold instantiate in R5; cbn [fsubst flat_disjunction fold_right neg tsubst fin_match] in R5.
  rewrite subst_numeral in R5.
  pose (F := fun flag : bool => if flag then less_equal (@numeral n i) (numeral b)
                                   else less_equal (numeral b) (numeral i)).
  apply (map_cases Γ F [true;false]); [exact R5|].
  intros [|] _; unfold F; [apply here_rule|].
  destruct (Nat.eq_dec i b) as [->|Hne]; [apply here_rule|].
  apply source_ex_falso; apply (implication_elim _ _ (less_equal (numeral b) (numeral i))); [apply above_bound; lia|apply here_rule].
Defined.

Print Assumptions list_cases.
Print Assumptions bound_cases.
Print Assumptions bound_instance.
Print Assumptions above_bound.
Print Assumptions numeral_order.
