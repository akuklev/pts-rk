(** The actual universal family premise of graph denotation, expressed as
    a positive bounded rule over set-coded original judgments. The candidate
    relation R is used only in a positive membership atom. This module does
    not assume that R already is denotation, and does not yet define the
    complete product/lambda/application rule operator. *)
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax Context.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes CardinalHierarchy HierarchyBounds SuppliedHierarchy
  BoundedModelData GlobalCodeChoice BoundedFormulas BoundedApplication.
From PTSrkBZCModel Require Import BoundedClosure DenotationCoding.
Import CodeUniverses.CodeUniverses.

Module BoundedDenotationFamily.
Module BC := BoundedClosure.BoundedClosure.
Module DC := DenotationCoding.DenotationCoding.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc fzero).
Local Abbreviation v2 := (fsucc (fsucc fzero)).
Local Abbreviation v3 := (fsucc (fsucc (fsucc fzero))).
Local Abbreviation v4 := (fsucc (fsucc (fsucc (fsucc fzero)))).
Local Abbreviation v5 := (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))).
Local Abbreviation v6 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))).
Local Abbreviation v7 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))).
Local Abbreviation v8 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))))).
Local Abbreviation v9 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))))))).
Local Abbreviation v10 := (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc (fsucc fzero)))))))))).

Definition node scope context valuation term value :=
  DC.tuple (List.cons scope (List.cons context (List.cons valuation
    (List.cons term (List.cons value nil))))).
Lemma node_valuation_extensional scope context valuation valuation' term value :
  EQ valuation valuation' ->
  EQ (node scope context valuation term value) (node scope context valuation' term value).
Proof.
  intro E; apply Couple_sound_right, Couple_sound_right, Couple_sound_left; exact E.
Qed.

Definition family_fields : list (Fin 11) :=
  List.cons v7 (List.cons v8 (List.cons v1 (List.cons v10 (List.cons v2 nil)))).
Definition family_guard : Bounded.Formula 11 :=
  Bounded.conj (applyValueF v4 v6 v3 v2)
    (Bounded.conj (Bounded.coupleF v1 v3 v9)
      (DC.tuple_formula family_fields (fun i => i) v4 v0)).

(** Free variables: H, semantic domain, family graph, child scope,
    child context, parent valuation, child term. The four binders introduce
    x, its result y, the extended valuation, and the child judgment. *)
Definition family_rule : BC.Rule 7 :=
  BC.every v1 (BC.some v1 (BC.some v2 (BC.some v3
    (BC.both (BC.guard family_guard) (BC.recursive v0))))).
Definition family_formula : Bounded.Formula 8 := BC.rule_formula family_rule fsucc fzero.
Definition family_env (H A g scope context valuation term : Ens) :=
  fin_match H (fin_match A (fin_match g (fin_match scope (fin_match context
    (fin_match valuation (fin_match term (fun i : Fin 0 => match i with end))))))).
Definition guard_env H A g scope context valuation term x y e j :=
  fin_match j (fin_match e (fin_match y (fin_match x
    (family_env H A g scope context valuation term)))).

Lemma graph_range_bound H g x y :
  IN g (global_graph_bound H) -> application g x y -> IN y H.
Proof.
  intros Hg Hxy. exact (proj2 (Couple_Prod_IN H H x y
    (IN_Power_INC (Prod H H) g Hg (Couple x y) Hxy))).
Qed.

Section Correctness.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma node_bound scope context valuation term value :
  IN scope H -> IN context H -> IN valuation H -> IN term H -> IN value H ->
  IN (node scope context valuation term value) H.
Proof.
  intros Hs Hc Hr Ht Hv; apply (DC.tuple_bound W H HW HO HH).
  intros z Hz; cbn in Hz; destruct Hz as [<-|[<-|[<-|[<-|[<-|[]]]]]]; assumption.
Qed.

Lemma family_guard_correct A g scope context valuation term x y e j :
  IN g (global_graph_bound H) -> IN scope H -> IN context H -> IN term H ->
  IN y H -> IN e H ->
  (Bounded.holds family_guard (guard_env H A g scope context valuation term x y e j) <->
    EQ y (apply_set g x) /\ EQ e (Couple x valuation) /\ EQ j (node scope context e term y)).
Proof.
  intros Hg Hs Hc Ht Hy He.
  set (r := guard_env H A g scope context valuation term x y e j).
  assert (EA : Bounded.holds (applyValueF v4 v6 v3 v2) r <-> EQ y (apply_set g x)).
  { apply apply_value_formula_correct; intros z Hz; exact (graph_range_bound H g x z Hg Hz). }
  assert (EC : Bounded.holds (Bounded.coupleF v1 v3 v9) r <-> EQ e (Couple x valuation)).
  { apply Bounded.couple_correct. }
  assert (ET : Bounded.holds (DC.tuple_formula family_fields (fun i => i) v4 v0) r <->
      EQ j (node scope context e term y)).
  { apply (DC.tuple_formula_correct W H HW HO HH); [apply EQ_refl |].
    intros i Hi; unfold family_fields in Hi; cbn in Hi.
    destruct Hi as [<-|[<-|[<-|[<-|[<-|[]]]]]]; exact Hs || exact Hc || exact He || exact Ht || exact Hy. }
  change ((Bounded.holds (applyValueF v4 v6 v3 v2) r /\
    Bounded.holds (Bounded.coupleF v1 v3 v9) r /\
    Bounded.holds (DC.tuple_formula family_fields (fun i => i) v4 v0) r) <->
    EQ y (apply_set g x) /\ EQ e (Couple x valuation) /\ EQ j (node scope context e term y)).
  rewrite EA, EC, ET; reflexivity.
Qed.

Theorem family_rule_correct A g scope context valuation term R :
  INC A H -> IN g (global_graph_bound H) -> IN scope H -> IN context H ->
  IN valuation H -> IN term H ->
  (BC.rule_holds family_rule (family_env H A g scope context valuation term) R <->
    forall x, IN x A -> exists y, IN y H /\ EQ y (apply_set g x) /\
      IN (node scope context (Couple x valuation) term y) R).
Proof.
  intros HA Hg Hs Hc Hr Ht.
  change ((forall x, IN x A -> exists y, IN y H /\ exists e, IN e H /\
    exists j, IN j H /\
      Bounded.holds family_guard (guard_env H A g scope context valuation term x y e j) /\ IN j R) <->
    forall x, IN x A -> exists y, IN y H /\ EQ y (apply_set g x) /\
      IN (node scope context (Couple x valuation) term y) R).
  split.
  - intros F x Hx; destruct (F x Hx) as [y [Hy [e [He [j [Hj [G Dj]]]]]]].
    apply (family_guard_correct A g scope context valuation term x y e j Hg Hs Hc Ht Hy He)
      in G as [Ey [Ee Ej]].
    exists y; split; [exact Hy |]. split; [exact Ey |].
    eapply IN_sound_left; [|exact Dj]. eapply EQ_tran; [exact Ej |].
    apply node_valuation_extensional; exact Ee.
  - intros F x Hx; destruct (F x Hx) as [y [Hy [Ey Dj]]].
    assert (He : IN (Couple x valuation) H).
    { apply (envelope_couple W H HW HH); [apply HA; exact Hx |exact Hr]. }
    exists y; split; [exact Hy |]. exists (Couple x valuation); split; [exact He |].
    exists (node scope context (Couple x valuation) term y); split.
    + apply node_bound; assumption.
    + split; [|exact Dj].
      apply (family_guard_correct A g scope context valuation term x y (Couple x valuation)
        (node scope context (Couple x valuation) term y) Hg Hs Hc Ht Hy He).
      split; [exact Ey |]. split; apply EQ_refl.
Qed.

(** This is the exact original binder/context/valuation shape. R remains an
    arbitrary candidate relation; no denotation-agreement premise is used. *)
Theorem original_family_rule_correct {n} (G : Ctx nat n) rho A B a g R :
  (forall i, IN (rho i) H) -> INC (decode a) H -> IN g (global_graph_bound H) ->
  (BC.rule_holds family_rule
    (family_env H (decode a) g (numeral (S n)) (DC.context_code (G & A))
      (DC.valuation_code rho) (DC.term_code B)) R <->
    forall x, IN x (decode a) -> exists y, IN y H /\ EQ y (apply_set g x) /\
      IN (DC.judgment_code (G & A) (fin_match x rho) B y) R).
Proof.
  intros Hr HA Hg; apply family_rule_correct; try assumption.
  - apply (DC.numeral_bound W H HO HH).
  - apply (DC.context_code_bound W H HW HO HH).
  - apply (DC.valuation_code_bound W H HW HO HH); exact Hr.
  - apply (DC.term_code_bound W H HW HO HH).
Qed.

Theorem original_family_formula_correct {n} (G : Ctx nat n) rho A B a g R :
  (forall i, IN (rho i) H) -> INC (decode a) H -> IN g (global_graph_bound H) ->
  (Bounded.holds family_formula (fin_match R
    (family_env H (decode a) g (numeral (S n)) (DC.context_code (G & A))
      (DC.valuation_code rho) (DC.term_code B))) <->
    forall x, IN x (decode a) -> exists y, IN y H /\ EQ y (apply_set g x) /\
      IN (DC.judgment_code (G & A) (fin_match x rho) B y) R).
Proof.
  intros Hr HA Hg; unfold family_formula; rewrite BC.rule_formula_correct.
  apply original_family_rule_correct; assumption.
Qed.
End Correctness.

Print Assumptions graph_range_bound.
Print Assumptions family_guard_correct.
Print Assumptions family_rule_correct.
Print Assumptions original_family_rule_correct.
Print Assumptions original_family_formula_correct.
End BoundedDenotationFamily.
