(** The atomic diagram of the physical Appendix A model in functional R. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteModel FiniteCodes.
From Robinson Require ModelDiagram.
From ModelData Require Table Lookup.
Import ListNotations FirstOrder FunctionalSyntax.

Theorem mem {n} G k i j (I : i < Table.size k) (J : j < Table.size k) :
  @ModelDiagram.reports n G (Lookup.cell k Table.memberb (numeral i) (numeral j))
    (FiniteCodes.member i j).
Proof.
  pose proof (Lookup.at_numerals G (Table.period k) (Table.membership k) i j) as [yes no].
  pose proof (Table.read k Table.memberb i j I J) as E.
  split; intro P; [apply yes,E,P | apply no; intro D; apply P,E,D].
Qed.

Theorem hier {n} G k i j (I : i < Table.size k) (J : j < Table.size k) :
  @ModelDiagram.reports n G (Lookup.cell k (Table.hierb k) (numeral i) (numeral j))
    (j = FiniteCodes.hull (S k) i).
Proof.
  pose proof (Lookup.at_numerals G (Table.period k) (Table.hierarchy k) i j) as [yes no].
  pose proof (Table.read k (Table.hierb k) i j I J) as E.
  unfold Table.hierb at 2 in E. rewrite Nat.eqb_eq in E.
  split; intro H; [apply yes,E,H|apply no; intro D; apply H,E,D].
Qed.

Theorem model_cells {n} G k (a b : FiniteModel.element k) :
  let i := FiniteModel.val k a in let j := FiniteModel.val k b in
  @ModelDiagram.reports n G (Lookup.cell k Table.memberb (numeral i) (numeral j))
    (FiniteModel.inc k a b) /\
  ModelDiagram.reports G (Lookup.cell k (Table.hierb k) (numeral i) (numeral j))
    (b = FiniteModel.level k a).
Proof.
  cbn zeta. split.
  - apply mem; apply FiniteModel.bound.
  - pose proof (@hier n G k _ _ (FiniteModel.bound k a) (FiniteModel.bound k b)) as [yes no].
    split; [intros ->; apply yes; reflexivity | intro H; apply no; intro E; apply H,FiniteModel.ext,E].
Qed.

Fixpoint conjunction_of {n} (xs : list nat) (P : nat -> formula n) :=
  match xs with [] => equal zero zero | i :: rest => conjunction (P i) (conjunction_of rest P) end.
Lemma conjunction_intro_all {n} G xs (P : nat -> formula n) :
  (forall i, In i xs -> derives G (P i)) -> derives G (conjunction_of xs P).
Proof.
  induction xs; intro all; cbn [conjunction_of]; [apply equality_refl|].
  apply conjunction_intro; [apply all; now left|apply IHxs; intros; apply all; now right].
Qed.

(** Every cell contributes its literal positive or negative lookup. *)
Definition diagram {n} k (c m h : term n) :=
  let xs := seq 0 (Table.size k) in
  conjunction_of xs (fun i => conjunction_of xs (fun j =>
    conjunction
      (Lookup.literal (Table.memberb i j) (Lookup.row c m (numeral i) (numeral j)))
      (Lookup.literal (Table.hierb k i j) (Lookup.row c h (numeral i) (numeral j))))).

Theorem at_level {n} G k :
  @derives n G (diagram k (numeral (Table.period k)) (numeral (Table.membership k))
                          (numeral (Table.hierarchy k))).
Proof.
  apply conjunction_intro_all; intros i I; apply in_seq in I.
  apply conjunction_intro_all; intros j J; apply in_seq in J.
  apply conjunction_intro; apply Lookup.ground; lia.
Qed.

Lemma hull_prefix i k x : i <= k -> x < Table.size i ->
  FiniteCodes.hull (S k) x = FiniteCodes.hull (S i) x.
Proof.
  intros ord bound; induction ord; [reflexivity|].
  rewrite FiniteCodes.hull_old; [exact IHord|].
  eapply Nat.lt_le_trans; [exact bound|apply FiniteCodes.tower_mono; lia].
Qed.

(** One larger table answers the entire earlier diagram, with the original
    signs, and all its parameters fit a single maximum-prefix price. *)
Theorem at_prefix {n} G i k (ord : i <= k) :
  @derives n G (diagram i (numeral (Table.period k)) (numeral (Table.membership k))
                          (numeral (Table.hierarchy k))).
Proof.
  apply conjunction_intro_all; intros x X; apply in_seq in X.
  apply conjunction_intro_all; intros y Y; apply in_seq in Y.
  assert (fits : Table.size i <= Table.size k) by (apply FiniteCodes.tower_mono; lia).
  apply conjunction_intro.
  - apply Lookup.ground; lia.
  - replace (Table.hierb i x y) with (Table.hierb k x y)
      by (unfold Table.hierb; rewrite (hull_prefix i k x ord); [reflexivity|lia]).
    apply Lookup.ground; lia.
Qed.

Corollary funded_prefix {n} G k :
  let b := Table.prefix k in
  Table.size k <= b /\ Table.period k <= b /\ Table.membership k <= b /\
  Table.hierarchy k <= b /\ forall i, i <= k ->
  @derives n G (diagram i (numeral (Table.period k)) (numeral (Table.membership k))
                          (numeral (Table.hierarchy k))).
Proof.
  cbn zeta. pose proof (Table.prefix_at k k (Nat.le_refl k)) as B.
  pose proof (Table.payload_bound k Table.memberb) as M.
  pose proof (Table.payload_bound k (Table.hierb k)) as H.
  unfold Table.membership,Table.hierarchy. repeat split; try lia.
  - unfold Table.bill in B; lia.
  - unfold Table.bill in B; lia.
  - intros i ord. exact (at_prefix G i k ord).
Qed.

Print Assumptions mem.
Print Assumptions hier.
Print Assumptions model_cells.
Print Assumptions at_level.
Print Assumptions at_prefix.
Print Assumptions funded_prefix.
