(** A bound on the ordinal that any externally finite H model can realize.
    The list need only cover the carrier up to its interpreted equality. *)
From Stdlib Require Import Lists.List Lia.
From Hw Require Import Syntax Theories HSetSemantics HSetoidSemantics
  HSetoidFacts HStandardNumerals.
Import ListNotations.

Section Carrier.
Variable M : h_setoid_structure.
Variable classic : h_classical.
Variable base : hs_model M.
Variable reps : list (hs_carrier M).
Hypothesis cover : forall a, exists b, In b reps /\ hs_equality M a b.

Local Lemma collect k :
  (forall j, j < k -> exists x, In x reps /\ hsn_numeral M j x) ->
  exists xs, length xs = k /\ NoDup xs /\ incl xs reps /\
    forall x, In x xs -> exists j, j < k /\ hsn_numeral M j x.
Proof.
  induction k as [|k IH]; intro available.
  - exists []; repeat split; [constructor|intros x H; inversion H|intros x H; inversion H].
  - destruct (IH ltac:(intros; apply available; lia)) as (xs & len & nd & incls & indices).
    destruct (available k ltac:(lia)) as (x & mem & num).
    exists (x :: xs); split; [cbn; lia|]. split.
    + constructor; [|exact nd]. intro old.
      destruct (indices x old) as (j & smaller & earlier).
      pose proof (hsn_numeral_index_unique M classic base j k x earlier num); lia.
    + split.
      * intros y [<-|old]; [exact mem|now apply incls].
      * intros y [<-|old]; [exists k; auto|].
        destruct (indices y old) as (j & smaller & earlier). exists j; split; [lia|exact earlier].
Qed.

Theorem numeral_requires_room n rho :
  hs_formula_denote M rho (Ex (numeral n)) -> S n <= length reps.
Proof.
  intros witnessed. apply (hss_denote_ex M classic) in witnessed as [a num].
  change (hs_formula_denote M (hs_extend M a rho) (hsn_numeral_template n)) in num.
  apply (hsn_numeral_template_denote M classic) in num.
  change (hsn_numeral M n a) in num.
  assert (available : forall j, j < S n -> exists x, In x reps /\ hsn_numeral M j x).
  { intros j Hj.
    destruct (hsn_numeral_below_exists M classic base n a num j ltac:(lia))
      as (b & nb & _).
    destruct (cover b) as (x & mem & same). exists x; split; [exact mem|].
    exact (hsn_numeral_proper M classic base j b x same nb). }
  destruct (collect (S n) available) as (xs & <- & nd & incls & _).
  now apply NoDup_incl_length.
Qed.

Theorem missed_literal_axiom rho :
  let n := length reps in
  axiom_formula THFinite (HNumeral n) = Some (Ex (numeral n)) /\
  ~ hs_formula_denote M rho (Ex (numeral n)).
Proof.
  split; [apply numeral_axiom_accepted|].
  intro H; apply numeral_requires_room in H; lia.
Qed.
End Carrier.

Print Assumptions numeral_requires_room.
Print Assumptions missed_literal_axiom.
