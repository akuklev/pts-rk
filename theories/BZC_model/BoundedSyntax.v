(** Bounded guards for the ORIGINAL annotated syntax and tuple valuations.
    Constructor recognition is exact, including lambda annotations. Variable
    lookup is defined below by bounded recursion, not a supplied lookup table.
    These are constituents of the denotation operator, not a complete bounded
    definition of original typing or a material BZC soundness theorem. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes HierarchyBounds SuppliedHierarchy BoundedFormulas
  BoundedFormulaTransport BoundedGraphs BoundedIteration BoundedRecursion.
From PTSrkBZCModel Require Import DenotationCoding.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedSyntax.
Module DC := DenotationCoding.DenotationCoding.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc fzero).
Local Abbreviation v2 := (fsucc (fsucc fzero)).
Local Abbreviation v3 := (fsucc (fsucc (fsucc fzero))).
Local Abbreviation v4 := (fsucc (fsucc (fsucc (fsucc fzero)))).
Local Abbreviation v5 := (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))).
Local Abbreviation v6 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))).
Local Abbreviation v7 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))).

Definition unary_env (t tag arg : Ens) := fin_match t (fin_match tag
  (fin_match arg (fun i : Fin 0 => match i with end))).
Definition unary_shape : Formula 3 := coupleF v0 v1 v2.

Theorem sort_shape_correct {n} (t : Term nat n) k :
  holds unary_shape (unary_env (DC.term_code t) (numeral 0) (numeral k)) <-> t = 𝓤 k.
Proof.
  unfold unary_shape; rewrite couple_correct; cbn [unary_env fin_match].
  change (EQ (DC.term_code t) (@DC.term_code n (𝓤 k)) <-> t = 𝓤 k).
  split; [apply DC.term_code_injective |intro E; subst; apply EQ_refl].
Qed.

Theorem variable_shape_correct {n} (t : Term nat n) (i : Fin n) :
  holds unary_shape (unary_env (DC.term_code t) (numeral 2) (numeral (DC.fin_index i))) <->
  t = var i.
Proof.
  unfold unary_shape; rewrite couple_correct; cbn [unary_env fin_match].
  change (EQ (DC.term_code t) (DC.term_code (var i)) <-> t = var i).
  split; [apply DC.term_code_injective |intro E; subst; apply EQ_refl].
Qed.

Lemma sort_tag_inversion {n} (t : Term nat n) index :
  EQ (DC.term_code t) (Couple (numeral 0) index) ->
  exists k, t = 𝓤 k /\ EQ index (numeral k).
Proof.
  destruct t as [k | A B | i | A body | f x]; cbn [DC.term_code]; intro E;
    pose proof (Couple_inj_left _ _ _ _ E) as Et;
    apply numeral_injective in Et; try discriminate.
  exists k; split; [reflexivity |apply EQ_sym; exact (Couple_inj_right _ _ _ _ E)].
Qed.

Lemma variable_tag_inversion {n} (t : Term nat n) index :
  EQ (DC.term_code t) (Couple (numeral 2) index) ->
  exists i, t = var i /\ EQ index (numeral (DC.fin_index i)).
Proof.
  destruct t as [k | A B | i | A body | f x]; cbn [DC.term_code]; intro E;
    pose proof (Couple_inj_left _ _ _ _ E) as Et;
    apply numeral_injective in Et; try discriminate.
  exists i; split; [reflexivity |apply EQ_sym; exact (Couple_inj_right _ _ _ _ E)].
Qed.

Definition binaryF {n} (H tag t a b : Fin n) : Formula n :=
  ex H (conj (coupleF (fsucc t) (fsucc tag) fzero)
    (coupleF fzero (fsucc a) (fsucc b))).

Lemma binary_formula_correct {n} (r : Fin n -> Ens) H tag t a b :
  IN (Couple (r a) (r b)) (r H) ->
  (holds (binaryF H tag t a b) r <-> EQ (r t) (Couple (r tag) (Couple (r a) (r b)))).
Proof.
  intro HB; unfold binaryF; cbn [holds].
  setoid_rewrite couple_correct; cbn [fin_match]; split.
  - intros [p [Hp [Et Ep]]]; eapply EQ_tran; [exact Et |apply Couple_sound_right; exact Ep].
  - intro Et; exists (Couple (r a) (r b)); split; [exact HB |].
    split; [exact Et |apply EQ_refl].
Qed.

Definition binary_env (H tag t a b : Ens) := fin_match H (fin_match tag (fin_match t
  (fin_match a (fin_match b (fun i : Fin 0 => match i with end))))).
Definition binary_shape : Formula 5 := binaryF v0 v1 v2 v3 v4.

Section Constructors.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma binary_term_shape {n k l} (t : Term nat n) tag (a : Term nat k) (b : Term nat l) :
  holds binary_shape (binary_env H (numeral tag) (DC.term_code t) (DC.term_code a) (DC.term_code b)) <->
  EQ (DC.term_code t) (Couple (numeral tag) (Couple (DC.term_code a) (DC.term_code b))).
Proof.
  unfold binary_shape; apply (binary_formula_correct
    (binary_env H (numeral tag) (DC.term_code t) (DC.term_code a) (DC.term_code b))
    v0 v1 v2 v3 v4).
  apply (DC.pair_bound W H HW HH); apply (DC.term_code_bound W H HW HO HH).
Qed.

Theorem product_shape_correct {n} (t A : Term nat n) (B : Term nat (S n)) :
  holds binary_shape (binary_env H (numeral 1) (DC.term_code t) (DC.term_code A) (DC.term_code B)) <->
  t = Π A B.
Proof.
  rewrite binary_term_shape.
  change (EQ (DC.term_code t) (DC.term_code (Π A B)) <-> t = Π A B).
  split; [apply DC.term_code_injective |intro E; subst; apply EQ_refl].
Qed.

Theorem lambda_shape_correct {n} (t A : Term nat n) (body : Term nat (S n)) :
  holds binary_shape (binary_env H (numeral 3) (DC.term_code t) (DC.term_code A) (DC.term_code body)) <->
  t = lam A body.
Proof.
  rewrite binary_term_shape.
  change (EQ (DC.term_code t) (DC.term_code (lam A body)) <-> t = lam A body).
  split; [apply DC.term_code_injective |intro E; subst; apply EQ_refl].
Qed.

Theorem application_shape_correct {n} (t f a : Term nat n) :
  holds binary_shape (binary_env H (numeral 4) (DC.term_code t) (DC.term_code f) (DC.term_code a)) <->
  t = app f a.
Proof.
  rewrite binary_term_shape.
  change (EQ (DC.term_code t) (DC.term_code (app f a)) <-> t = app f a).
  split; [apply DC.term_code_injective |intro E; subst; apply EQ_refl].
Qed.
End Constructors.

Theorem context_extension_correct {n} (G : Ctx nat n) A e :
  holds unary_shape (unary_env e (DC.context_code G) (DC.term_code A)) <->
  EQ e (DC.context_code (G & A)).
Proof. unfold unary_shape; rewrite couple_correct; reflexivity. Qed.

Theorem valuation_extension_correct {n} (rho : Fin n -> Ens) x e :
  holds unary_shape (unary_env e x (DC.valuation_code rho)) <->
  EQ e (DC.valuation_code (fin_match x rho)).
Proof. unfold unary_shape; rewrite couple_correct; reflexivity. Qed.

Theorem scope_successor_correct m n :
  holds (singletonF v0 v1)
    (fin_match (numeral m) (fin_match (numeral n) (fun i : Fin 0 => match i with end))) <->
  m = S n.
Proof.
  rewrite singleton_correct; change (EQ (numeral m) (numeral (S n)) <-> m = S n).
  split; [apply numeral_injective |intro E; subst; apply EQ_refl].
Qed.

(** A bounded tail relation, with the empty tuple fixed. It need not be
    total on malformed sets: recursion correctness only uses actual tuple
    tails. No native range of those tails is collected. *)
Definition tail_certificate : Formula 3 :=
  disj (conj (emptyF v1) (emptyF v0))
    (ex v2 (coupleF v2 v0 v1)).
Definition tail_parameters (H : Ens) :=
  fin_match H (fun i : Fin 0 => match i with end).
Definition tail_graph H := bounded_formula_graph tail_certificate (tail_parameters H) H H.

Theorem tail_graph_application H x y :
  application (tail_graph H) x y <-> IN x H /\ IN y H /\
    ((EQ x Vide /\ EQ y Vide) \/ exists a, IN a H /\ EQ x (Couple a y)).
Proof.
  unfold tail_graph; rewrite bounded_formula_graph_spec.
  unfold tail_certificate; cbn [holds].
  setoid_rewrite empty_correct; setoid_rewrite couple_correct; reflexivity.
Qed.

Lemma empty_not_pair a b : ~ EQ Vide (Couple a b).
Proof.
  intro E; assert (Hi : IN (Sing a) Vide).
  { eapply IN_sound_right; [apply EQ_sym; exact E |apply IN_Paire_left]. }
  destruct (Vide_est_vide (Sing a) Hi).
Qed.

Lemma tail_graph_empty H x y :
  EQ x Vide -> application (tail_graph H) x y -> EQ y Vide.
Proof.
  intros Ex Hy; apply tail_graph_application in Hy as [_ [_ [[_ Ey]|[a [_ Ep]]]]].
  - exact Ey.
  - exfalso; apply (empty_not_pair a y); eapply EQ_tran; [apply EQ_sym; exact Ex |exact Ep].
Qed.

Lemma tail_graph_pair H x y a b :
  EQ x (Couple a b) -> application (tail_graph H) x y -> EQ y b.
Proof.
  intros Ex Hy; apply tail_graph_application in Hy as [_ [_ [[E0 _]|[a' [_ Ep]]]]].
  - exfalso; apply (empty_not_pair a b); eapply EQ_tran; [apply EQ_sym; exact E0 |exact Ex].
  - apply EQ_sym; apply (Couple_inj_right a b a' y).
    eapply EQ_tran; [apply EQ_sym; exact Ex |exact Ep].
Qed.

Fixpoint valuation_tail {n} : (Fin n -> Ens) -> nat -> Ens :=
  match n with
  | 0 => fun _ _ => Vide
  | S k => fun rho j => match j with
    | 0 => DC.valuation_code rho
    | S j => valuation_tail (fun i => rho (fsucc i)) j
    end
  end.

Lemma valuation_tail_zero {n} (rho : Fin n -> Ens) :
  valuation_tail rho 0 = DC.valuation_code rho.
Proof. destruct n; reflexivity. Qed.

Section Lookup.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma valuation_tail_bound {n} (rho : Fin n -> Ens) :
  (forall i, IN (rho i) H) -> forall k, IN (valuation_tail rho k) H.
Proof.
  revert rho; induction n; intros rho HB k; cbn [valuation_tail].
  - exact (DC.numeral_bound W H HO HH 0).
  - destruct k; [exact (DC.valuation_code_bound W H HW HO HH rho HB) |].
    apply IHn; intro i; apply HB.
Qed.

Lemma valuation_tail_step {n} (rho : Fin n -> Ens) :
  (forall i, IN (rho i) H) -> forall k,
  application (tail_graph H) (valuation_tail rho k) (valuation_tail rho (S k)).
Proof.
  revert rho; induction n; intros rho HB k.
  - apply tail_graph_application; split; [apply valuation_tail_bound; exact HB |].
    split; [apply valuation_tail_bound; exact HB |]. left; split; apply EQ_refl.
  - destruct k as [|k].
    + apply tail_graph_application; split; [apply valuation_tail_bound; exact HB |].
      split; [apply valuation_tail_bound; exact HB |]. right; exists (rho fzero).
      split; [apply HB |]. cbn [valuation_tail DC.valuation_code].
      rewrite valuation_tail_zero; apply EQ_refl.
    + cbn [valuation_tail]; apply IHn; intro i; apply HB.
Qed.

Lemma valuation_tail_unique {n} (rho : Fin n -> Ens) k x y :
  EQ x (valuation_tail rho k) -> application (tail_graph H) x y ->
  EQ y (valuation_tail rho (S k)).
Proof.
  revert rho k; induction n; intros rho k Ex Hy.
  - exact (tail_graph_empty H x y Ex Hy).
  - destruct k as [|k].
    + cbn [valuation_tail] in *; rewrite valuation_tail_zero.
      exact (tail_graph_pair H x y (rho fzero)
        (DC.valuation_code (fun i => rho (fsucc i))) Ex Hy).
    + cbn [valuation_tail] in *; eapply IHn; [exact Ex |exact Hy].
Qed.

Theorem valuation_iteration_correct {n} (rho : Fin n -> Ens) k t :
  (forall i, IN (rho i) H) ->
  (holds carrier_iteration_certificate
    (fin_match t (fin_match (numeral k) (recursion_parameters H (tail_graph H) (DC.valuation_code rho)))) <->
    EQ t (valuation_tail rho k)).
Proof.
  intro HB; rewrite <- (valuation_tail_zero rho).
  apply (recursion_certificate_correct H (tail_graph H) (valuation_tail rho)).
  - exact (valuation_tail_bound rho HB).
  - exact (valuation_tail_step rho HB).
  - intros j x y; apply valuation_tail_unique.
  - apply EQ_refl.
Qed.

Lemma valuation_tail_head {n} (i : Fin n) (rho : Fin n -> Ens) :
  (forall j, IN (rho j) H) -> exists rest, IN rest H /\
    EQ (valuation_tail rho (DC.fin_index i)) (Couple (rho i) rest).
Proof.
  revert rho; induction i; intros rho HB.
  - exists (DC.valuation_code (fun j => rho (fsucc j))); split.
    + apply (DC.valuation_code_bound W H HW HO HH); intro j; apply HB.
    + apply EQ_refl.
  - cbn [DC.fin_index valuation_tail]; apply IHi; intro j; apply HB.
Qed.

(** Free variables: value, index, valuation, H, tail graph, omega,
    Power(omega x H), zero. The recursive relation is itself bounded by
    Power(omega x H); it is not a native lookup function parameter. *)
Definition lookup_certificate : Formula 8 :=
  ex v3 (conj
    (iterationValueF (fsucc v6) (fsucc v5) (fsucc v3) (fsucc v4)
      (fsucc v7) (fsucc v2) (fsucc v1) v0)
    (ex (fsucc v3) (coupleF v1 v2 v0))).
Definition lookup_env (rho index value : Ens) :=
  fin_match value (fin_match index (fin_match rho (fin_match H
    (fin_match (tail_graph H) (fin_match omega_codes
      (fin_match (Power (Prod omega_codes H)) (fin_match (numeral 0)
        (fun i : Fin 0 => match i with end)))))))).

Theorem valuation_lookup_formula_correct {n} (rho : Fin n -> Ens) (i : Fin n) value :
  (forall j, IN (rho j) H) ->
  (holds lookup_certificate
    (lookup_env (DC.valuation_code rho) (numeral (DC.fin_index i)) value) <->
    EQ value (rho i)).
Proof.
  intro HB.
  assert (EI : forall t,
    holds (iterationValueF (fsucc v6) (fsucc v5) (fsucc v3) (fsucc v4)
      (fsucc v7) (fsucc v2) (fsucc v1) v0)
      (fin_match t (lookup_env (DC.valuation_code rho) (numeral (DC.fin_index i)) value)) <->
    EQ t (valuation_tail rho (DC.fin_index i))).
  { intro t; pose proof (valuation_iteration_correct rho (DC.fin_index i) t HB) as E.
    unfold carrier_iteration_certificate in E.
    rewrite iteration_value_formula_correct in E.
    rewrite iteration_value_formula_correct; exact E. }
  unfold lookup_certificate; cbn [holds]; setoid_rewrite EI.
  setoid_rewrite couple_correct; cbn [lookup_env fin_match].
  destruct (valuation_tail_head i rho HB) as [rest [Hr Ep]]. split.
  - intros [t [_ [Et [r [_ Etr]]]]].
    apply (Couple_inj_left value r (rho i) rest).
    eapply EQ_tran; [apply EQ_sym; exact Etr |]. eapply EQ_tran; [exact Et |exact Ep].
  - intro Ev; exists (valuation_tail rho (DC.fin_index i)); split.
    + apply valuation_tail_bound; exact HB.
    + split; [apply EQ_refl |]. exists rest; split; [exact Hr |].
      eapply EQ_tran; [exact Ep |apply Couple_sound_left; apply EQ_sym; exact Ev].
Qed.
End Lookup.

Print Assumptions sort_shape_correct.
Print Assumptions variable_shape_correct.
Print Assumptions product_shape_correct.
Print Assumptions lambda_shape_correct.
Print Assumptions application_shape_correct.
Print Assumptions context_extension_correct.
Print Assumptions valuation_extension_correct.
Print Assumptions scope_successor_correct.
Print Assumptions tail_graph_application.
Print Assumptions valuation_iteration_correct.
Print Assumptions valuation_lookup_formula_correct.
End BoundedSyntax.
