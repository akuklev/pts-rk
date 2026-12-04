(** Uniform bounded guard for the rank hypotheses of the actual semantic
    operations. The two ranks and their universes are quantified set codes;
    no native family predicate or uniform rank bound is a formula parameter. *)
From Equations Require Import Equations.
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes CodeHierarchyBounds CardinalHierarchy HierarchyBounds
  SuppliedHierarchy GlobalCodeChoice BoundedFormulas BoundedFormulaTransport
  BoundedApplication BoundedUniverses BoundedDecoder.
From PTSrkBZCModel Require Import BoundedSemanticOperations.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedDenotationRanks.
Module BO := BoundedSemanticOperations.BoundedSemanticOperations.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).
Local Abbreviation v7 := (fsucc v6).
Local Abbreviation v8 := (fsucc v7).
Local Abbreviation v9 := (fsucc v8).
Local Definition up2 {n} (i : Fin n) := fsucc (fsucc i).

Definition family_valuesF {q} (H A b U : Fin q) : Formula q :=
  all A (ex (fsucc U) (applyValueF (up2 H) (up2 b) v1 v0)).
Lemma family_values_formula_correct {q} (r : Fin q -> Ens) H A b U :
  IN (r b) (global_graph_bound (r H)) ->
  (holds (family_valuesF H A b U) r <-> forall x, IN x (r A) -> IN (apply_set (r b) x) (r U)).
Proof.
  intro Hb; unfold family_valuesF; cbn [holds]; split.
  - intros F x Hx; destruct (F x Hx) as [y [Hy E]].
    apply apply_value_formula_correct in E.
    + eapply IN_sound_left; [exact E |exact Hy].
    + intros z Hz; exact (BO.graph_range_bound (r H) (r b) x z Hb Hz).
  - intros F x Hx; exists (apply_set (r b) x); split; [apply F; exact Hx |].
    apply apply_value_formula_correct; [|apply EQ_refl].
    intros z Hz; exact (BO.graph_range_bound (r H) (r b) x z Hb Hz).
Qed.

Definition rank_guardF {q} (H D U PO a b A m n : Fin q) : Formula q :=
  ex PO (ex (fsucc PO)
    (conj (applicationF (up2 U) (up2 m) v1)
      (conj (applicationF (up2 U) (up2 n) v0)
        (conj (member (up2 a) v1)
          (conj (applicationF (up2 D) (up2 a) (up2 A))
            (family_valuesF (up2 H) (up2 A) (up2 b) v0)))))).

Section Correctness.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Theorem rank_guard_formula_correct {q} (r : Fin q -> Ens) h D U PO a b A m n i j :
  r h = H -> r D = bounded_decoder H -> r U = bounded_universe_graph ->
  r PO = Power omega_codes -> EQ (r m) (numeral i) -> EQ (r n) (numeral j) ->
  IN (r b) (global_graph_bound H) ->
  (holds (rank_guardF h D U PO a b A m n) r <->
    IN (r a) (CodeUniverses.CodeUniverses.U i) /\ EQ (r A) (decode (r a)) /\
    forall x, IN x (decode (r a)) -> IN (apply_set (r b) x) (CodeUniverses.CodeUniverses.U j)).
Proof.
  intros Eh ED EU EP Em En Hb; unfold rank_guardF; cbn [holds].
  assert (EF : forall X Y,
    holds (family_valuesF (up2 h) (up2 A) (up2 b) v0) (fin_match Y (fin_match X r)) <->
    forall x, IN x (r A) -> IN (apply_set (r b) x) Y).
  { intros X Y.
    assert (Hb' : IN (r b) (global_graph_bound (r h))) by now rewrite Eh.
    pose proof (family_values_formula_correct (fin_match Y (fin_match X r))
      (up2 h) (up2 A) (up2 b) v0 Hb') as F.
    exact F. }
  setoid_rewrite EF; setoid_rewrite application_correct; cbn [up2 fin_match eq_rect].
  rewrite ED, EU, EP; split.
  - intros (X & HX & Y & HY & HXi & HYj & Ha & HAd & HF).
    assert (HX' : application bounded_universe_graph (numeral i) X).
    { eapply application_arguments; [apply EQ_refl |exact Em |apply EQ_refl |exact HXi]. }
    assert (HY' : application bounded_universe_graph (numeral j) Y).
    { eapply application_arguments; [apply EQ_refl |exact En |apply EQ_refl |exact HYj]. }
    apply bounded_universe_graph_application in HX'; apply bounded_universe_graph_application in HY'.
    apply (bounded_decoder_application W H HW HO HH) in HAd as [_ EA].
    split; [eapply IN_sound_right; [exact HX' |exact Ha] |]; split; [exact EA |].
    intros x Hx; eapply IN_sound_right; [exact HY' |apply HF].
    eapply IN_sound_right; [apply EQ_sym; exact EA |exact Hx].
  - intros (Ha & EA & HF).
    exists (CodeUniverses.CodeUniverses.U i); split;
      [apply INC_IN_Power, universe_subset_omega |].
    exists (CodeUniverses.CodeUniverses.U j); split;
      [apply INC_IN_Power, universe_subset_omega |].
    split.
    + eapply application_arguments; [apply EQ_refl |apply EQ_sym; exact Em |apply EQ_refl |].
      apply bounded_universe_graph_application, EQ_refl.
    + split.
      * eapply application_arguments; [apply EQ_refl |apply EQ_sym; exact En |apply EQ_refl |].
        apply bounded_universe_graph_application, EQ_refl.
      * split; [exact Ha |]; split.
        -- apply (bounded_decoder_application W H HW HO HH); split;
             [apply (universe_subset_omega i); exact Ha |exact EA].
        -- intros x Hx; apply HF; eapply IN_sound_right; [exact EA |exact Hx].
Qed.

(** Environment: decoded domain, family graph, domain code, H, decoder,
    universe graph, omega, Power omega, graph bound. *)
Definition uniform_env a b A := fin_match A (fin_match b (fin_match a (fin_match H
  (fin_match (bounded_decoder H) (fin_match bounded_universe_graph (fin_match omega_codes
    (fin_match (Power omega_codes) (fin_match (global_graph_bound H)
      (fun z : Fin 0 => match z with end))))))))).
Definition uniform_family_formula : Formula 9 :=
  conj (member v1 v8) (ex v6 (ex v7 (rank_guardF v5 v6 v7 v9 v4 v3 v2 v1 v0))).
Theorem uniform_family_formula_correct a b A :
  holds uniform_family_formula (uniform_env a b A) <->
  IN b (global_graph_bound H) /\ exists i j,
    IN a (U i) /\ EQ A (decode a) /\ forall x, IN x (decode a) -> IN (apply_set b x) (U j).
Proof.
  unfold uniform_family_formula; cbn [holds]; split.
  - intros [Hb (m & Hm & n & Hn & HC)]; split; [exact Hb |].
    apply omega_membership in Hm as [i Ei]; apply omega_membership in Hn as [j Ej]; exists i, j.
    exact (proj1 (rank_guard_formula_correct (fin_match n (fin_match m (uniform_env a b A)))
      v5 v6 v7 v9 v4 v3 v2 v1 v0 i j eq_refl eq_refl eq_refl eq_refl Ei Ej Hb) HC).
  - intros [Hb (i & j & HA)]; split; [exact Hb |].
    exists (numeral i); split; [apply numeral_in_omega |]; exists (numeral j); split;
      [apply numeral_in_omega |].
    exact (proj2 (rank_guard_formula_correct
      (fin_match (numeral j) (fin_match (numeral i) (uniform_env a b A)))
      v5 v6 v7 v9 v4 v3 v2 v1 v0 i j eq_refl eq_refl eq_refl eq_refl
      (EQ_refl _) (EQ_refl _) Hb) HA).
Qed.
End Correctness.

Print Assumptions family_values_formula_correct.
Print Assumptions rank_guard_formula_correct.
Print Assumptions uniform_family_formula_correct.
End BoundedDenotationRanks.
