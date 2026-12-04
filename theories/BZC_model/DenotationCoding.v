(** Faithful set codes for original annotated terms, contexts, valuations
    and denotation judgments. A supplied powerset envelope H itself bounds
    EVERY finite judgment whose values are in H; no collection of a further
    hierarchy is needed. Native coding and its correctness are proved here.
    This is not yet a bounded formula for the recursive denotation rules. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context Typing Ranks Preservation.
From PTSrkModel Require Import CodeUniverses CountableCodes HierarchyBounds
  SuppliedHierarchy BoundedModelData CardinalClassification CountableDichotomy
  GlobalOperations Denotation InterpretedContexts BoundedFormulas
  BoundedFormulaTransport.
From PTSrkBZCModel Require Import GraphDenotation.
Import CodeUniverses.CodeUniverses.

Module DenotationCoding.
Module GD := GraphDenotation.GraphDenotation.

Fixpoint fin_index {n} (i : Fin n) : nat :=
  match i with @fzero _ => 0 | @fsucc _ j => S (fin_index j) end.
Lemma fin_index_injective {n} (i j : Fin n) : fin_index i = fin_index j -> i = j.
Proof.
  revert j; induction i; intro j; dependent elimination j; cbn [fin_index];
    intro E; try discriminate; f_equal; auto.
Qed.

Fixpoint term_code {n} (t : Term nat n) : Ens :=
  match t with
  | 𝓤 i => Couple (numeral 0) (numeral i)
  | Π A B => Couple (numeral 1) (Couple (term_code A) (term_code B))
  | var i => Couple (numeral 2) (numeral (fin_index i))
  | lam A t => Couple (numeral 3) (Couple (term_code A) (term_code t))
  | app t u => Couple (numeral 4) (Couple (term_code t) (term_code u))
  end.

Theorem term_code_injective {n} (t u : Term nat n) : EQ (term_code t) (term_code u) -> t = u.
Proof.
  revert u; induction t; intros u E; destruct u; cbn [term_code] in E;
    pose proof (Couple_inj_left _ _ _ _ E) as Et;
    apply numeral_injective in Et; try discriminate;
    pose proof (Couple_inj_right _ _ _ _ E) as Ep.
  - apply numeral_injective in Ep; subst; reflexivity.
  - f_equal; [apply IHt1 |apply IHt2]; [exact (Couple_inj_left _ _ _ _ Ep) |exact (Couple_inj_right _ _ _ _ Ep)].
  - apply numeral_injective, fin_index_injective in Ep; subst; reflexivity.
  - f_equal; [apply IHt1 |apply IHt2]; [exact (Couple_inj_left _ _ _ _ Ep) |exact (Couple_inj_right _ _ _ _ Ep)].
  - f_equal; [apply IHt1 |apply IHt2]; [exact (Couple_inj_left _ _ _ _ Ep) |exact (Couple_inj_right _ _ _ _ Ep)].
Qed.

Fixpoint context_code {n} (G : Ctx nat n) : Ens :=
  match G with ε => Vide | G & A => Couple (context_code G) (term_code A) end.
Theorem context_code_injective {n} (G D : Ctx nat n) :
  EQ (context_code G) (context_code D) -> G = D.
Proof.
  revert D; induction G; intros D E; dependent elimination D; [reflexivity |].
  cbn [context_code] in E; f_equal.
  - apply IHG; exact (Couple_inj_left _ _ _ _ E).
  - apply term_code_injective; exact (Couple_inj_right _ _ _ _ E).
Qed.

Fixpoint valuation_code {n} : (Fin n -> Ens) -> Ens :=
  match n with
  | 0 => fun _ => Vide
  | S k => fun rho => Couple (rho fzero) (valuation_code (fun i => rho (fsucc i)))
  end.

Theorem valuation_code_extensional {n} (rho rho' : Fin n -> Ens) :
  valuation_eq rho rho' -> EQ (valuation_code rho) (valuation_code rho').
Proof.
  revert rho rho'; induction n; intros rho rho' E; cbn [valuation_code]; [apply EQ_refl |].
  eapply EQ_tran; [apply Couple_sound_left; apply E |].
  apply Couple_sound_right, IHn; intro i; apply E.
Qed.
Theorem valuation_code_injective {n} (rho rho' : Fin n -> Ens) :
  EQ (valuation_code rho) (valuation_code rho') -> valuation_eq rho rho'.
Proof.
  revert rho rho'; induction n; intros rho rho' E i; dependent elimination i;
    cbn [valuation_code] in E.
  - exact (Couple_inj_left _ _ _ _ E).
  - exact (IHn (fun i => rho (fsucc i)) (fun i => rho' (fsucc i))
      (Couple_inj_right _ _ _ _ E) f).
Qed.

Fixpoint tuple (xs : list Ens) : Ens :=
  match xs with nil => Vide | List.cons x xs => Couple x (tuple xs) end.
Definition judgment_code {n} (G : Ctx nat n) (rho : Fin n -> Ens) (t : Term nat n) (v : Ens) :=
  tuple (List.cons (numeral n) (List.cons (context_code G)
    (List.cons (valuation_code rho) (List.cons (term_code t) (List.cons v nil))))).

Theorem judgment_scope_injective {n m} (G : Ctx nat n) rho t v
  (D : Ctx nat m) rho' u w :
  EQ (judgment_code G rho t v) (judgment_code D rho' u w) -> n = m.
Proof. intro E; apply numeral_injective; exact (Couple_inj_left _ _ _ _ E). Qed.

Theorem judgment_code_injective {n} (G D : Ctx nat n) rho rho' t u v w :
  EQ (judgment_code G rho t v) (judgment_code D rho' u w) ->
  G = D /\ valuation_eq rho rho' /\ t = u /\ EQ v w.
Proof.
  intro E; pose proof (Couple_inj_right _ _ _ _ E) as E1.
  pose proof (Couple_inj_right _ _ _ _ E1) as E2.
  pose proof (Couple_inj_right _ _ _ _ E2) as E3.
  pose proof (Couple_inj_right _ _ _ _ E3) as E4.
  split; [apply context_code_injective; exact (Couple_inj_left _ _ _ _ E1) |].
  split; [apply valuation_code_injective; exact (Couple_inj_left _ _ _ _ E2) |].
  split; [apply term_code_injective; exact (Couple_inj_left _ _ _ _ E3) |].
  exact (Couple_inj_left _ _ _ _ E4).
Qed.

Section Envelope.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma numeral_bound n : IN (numeral n) H.
Proof. apply (omega_subset_envelope W H HO HH), numeral_in_omega. Qed.
Lemma pair_bound x y : IN x H -> IN y H -> IN (Couple x y) H.
Proof. exact (envelope_couple W H HW HH x y). Qed.

Theorem term_code_bound {n} (t : Term nat n) : IN (term_code t) H.
Proof.
  induction t; cbn [term_code]; apply pair_bound; try apply numeral_bound;
    apply pair_bound; assumption.
Qed.
Theorem context_code_bound {n} (G : Ctx nat n) : IN (context_code G) H.
Proof.
  induction G; cbn [context_code]; [exact (numeral_bound 0) |].
  apply pair_bound; [exact IHG |apply term_code_bound].
Qed.
Theorem valuation_code_bound {n} (rho : Fin n -> Ens) :
  (forall i, IN (rho i) H) -> IN (valuation_code rho) H.
Proof.
  revert rho; induction n; intros rho HB; cbn [valuation_code]; [exact (numeral_bound 0) |].
  apply pair_bound; [apply HB |apply IHn; intro i; apply HB].
Qed.
Theorem tuple_bound xs : (forall x, In x xs -> IN x H) -> IN (tuple xs) H.
Proof.
  induction xs as [|x xs IH]; intro HB; cbn [tuple]; [exact (numeral_bound 0) |].
  apply pair_bound; [apply HB; left; reflexivity |apply IH; intros y Hy; apply HB; right; exact Hy].
Qed.
Theorem judgment_code_bound {n} (G : Ctx nat n) rho t v :
  (forall i, IN (rho i) H) -> IN v H -> IN (judgment_code G rho t v) H.
Proof.
  intros Hr Hv; unfold judgment_code; apply tuple_bound.
  intros x Hx; cbn in Hx; destruct Hx as [<-|[<-|[<-|[<-|[<-|[]]]]]];
    auto using numeral_bound, context_code_bound, valuation_code_bound, term_code_bound.
Qed.

(** A syntactically bounded certificate for a tuple, with no new function
    symbols in the first-order language. The intermediate tails range over H.
    The renaming argument keeps recursive calls structurally smaller. *)
Fixpoint tuple_formula {k} (xs : list (Fin k)) {n}
  (f : Fin k -> Fin n) (bound code : Fin n) : Bounded.Formula n :=
  match xs with
  | nil => Bounded.emptyF code
  | List.cons x xs => Bounded.ex bound
      (Bounded.conj (Bounded.coupleF (fsucc code) (fsucc (f x)) fzero)
        (tuple_formula xs (fun i => fsucc (f i)) (fsucc bound) fzero))
  end.

Theorem tuple_formula_correct {k} (xs : list (Fin k)) :
  forall n (f : Fin k -> Fin n) bound code r,
  EQ (r bound) H -> (forall i, In i xs -> IN (r (f i)) H) ->
  (Bounded.holds (tuple_formula xs f bound code) r <->
    EQ (r code) (tuple (map (fun i => r (f i)) xs))).
Proof.
  induction xs as [|x xs IH]; intros n f bound code r EH HB.
  - apply Bounded.empty_correct.
  - cbn [tuple_formula Bounded.holds]. setoid_rewrite Bounded.couple_correct.
    assert (ET : forall y,
      Bounded.holds (tuple_formula xs (fun i => fsucc (f i)) (fsucc bound) fzero) (fin_match y r) <->
      EQ y (tuple (map (fun i => r (f i)) xs))).
    { intro y; apply IH; [exact EH |]. intros i Hi; apply HB; right; exact Hi. }
    setoid_rewrite ET; cbn [fin_match map tuple].
    split.
    + intros [y [_ [EC EY]]]; eapply EQ_tran; [exact EC |apply Couple_sound_right; exact EY].
    + intro EC; exists (tuple (map (fun i => r (f i)) xs)); split.
      * eapply IN_sound_right; [apply EQ_sym; exact EH |].
        apply tuple_bound; intros z Hz; apply in_map_iff in Hz as [i [<- Hi]].
        apply HB; right; exact Hi.
      * split; [exact EC |apply EQ_refl].
Qed.
End Envelope.

(** Membership of a concrete judgment in a candidate relation D is already
    bounded syntax. Construction of the correct D by the actual denotation
    rules is separate from this faithful lookup certificate. *)
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc fzero).
Local Abbreviation v2 := (fsucc (fsucc fzero)).
Local Abbreviation v3 := (fsucc (fsucc (fsucc fzero))).
Local Abbreviation v4 := (fsucc (fsucc (fsucc (fsucc fzero)))).
Local Abbreviation v5 := (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))).
Local Abbreviation v6 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))).

Definition judgment_slots : list (Fin 7) :=
  List.cons v2 (List.cons v3 (List.cons v4 (List.cons v5 (List.cons v6 nil)))).
Definition judgment_member_formula : Bounded.Formula 7 :=
  Bounded.ex v0 (Bounded.conj
    (tuple_formula judgment_slots fsucc v1 v0) (Bounded.member v0 v2)).
Definition judgment_env {n} H D (G : Ctx nat n) (rho : Fin n -> Ens) (t : Term nat n) v :=
  fin_match H (fin_match D (fin_match (numeral n) (fin_match (context_code G)
    (fin_match (valuation_code rho) (fin_match (term_code t)
      (fin_match v (fun i : Fin 0 => match i with end))))))).

Theorem judgment_member_correct W H D {n} (G : Ctx nat n) rho t v :
  transitive_set W -> INC omega_codes W -> tower_envelope W H ->
  (forall i, IN (rho i) H) -> IN v H ->
  (Bounded.holds judgment_member_formula (judgment_env H D G rho t v) <->
    IN (judgment_code G rho t v) D).
Proof.
  intros HW HO HH Hr Hv.
  unfold judgment_member_formula; cbn [Bounded.holds].
  assert (ET : forall j,
    Bounded.holds (tuple_formula judgment_slots fsucc v1 v0)
      (fin_match j (judgment_env H D G rho t v)) <-> EQ j (judgment_code G rho t v)).
  { intro j; apply (tuple_formula_correct W H HW HO HH).
    - apply EQ_refl.
    - intros i Hi; unfold judgment_slots in Hi; cbn in Hi.
      destruct Hi as [<-|[<-|[<-|[<-|[<-|[]]]]]]; cbn [judgment_env fin_match].
      + exact (numeral_bound W H HO HH n).
      + exact (context_code_bound W H HW HO HH G).
      + exact (valuation_code_bound W H HW HO HH rho Hr).
      + exact (term_code_bound W H HW HO HH t).
      + exact Hv. }
  setoid_rewrite ET; cbn [judgment_env fin_match]. split.
  - intros [j [_ [E Hj]]]; exact (IN_sound_left j _ D E Hj).
  - intro Hj; exists (judgment_code G rho t v); split.
    + exact (judgment_code_bound W H HW HO HH G rho t v Hr Hv).
    + split; [apply EQ_refl |exact Hj].
Qed.

Section TypedBound.
Variables W H s : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.
Variable classical_logic : forall P : Prop, P \/ ~ P.
Hypothesis comparison : cardinal_comparability.
Hypothesis gap : infinite_powerset_gap.
Hypothesis choice : family_choice.
Hypothesis selector : selects_global_witnesses H s.

Theorem original_judgment_bound {n} (G : Ctx nat n) rho t T v :
  @wf nat RankSorts n G -> @typ nat RankSorts n G t T -> valid_valuation H s G rho ->
  Denotation.denotes H s n G rho t v -> IN (judgment_code G rho t v) H.
Proof.
  intros HG HT HV Dt; apply (judgment_code_bound W H HW HO HH).
  - exact (GD.original_valuation_bound W H s HW HO HH classical_logic comparison gap choice selector n G rho HG HV).
  - exact (GD.original_value_bound W H s HW HO HH classical_logic comparison gap choice selector n G rho t T v HG HT HV Dt).
Qed.
End TypedBound.

Print Assumptions term_code_injective.
Print Assumptions context_code_injective.
Print Assumptions valuation_code_injective.
Print Assumptions judgment_scope_injective.
Print Assumptions judgment_code_injective.
Print Assumptions judgment_code_bound.
Print Assumptions tuple_formula_correct.
Print Assumptions judgment_member_correct.
Print Assumptions original_judgment_bound.
End DenotationCoding.
