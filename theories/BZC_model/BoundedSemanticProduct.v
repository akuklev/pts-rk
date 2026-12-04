(** Bounded guards for the ACTUAL dependent-function set used by original
    denotation. Families are code-valued graphs, not native functions in the
    formula. The decoder is the previously certified bounded decoder. No
    selector, cardinal classification, Choice or semantic soundness premise
    is required for the equivalence proved here. This is one guard of the
    denotation operator, not the complete least-closure interpretation. *)
From ZFC Require Import Sets Axioms Cartesian.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import SetFunctions SetApplication CodeUniverses
  CountableCodes CardinalHierarchy HierarchyBounds SuppliedHierarchy
  GlobalCodeChoice GlobalOperations BoundedFormulas BoundedApplication
  BoundedProducts BoundedDecoder BoundedModelData.
Import Bounded CodeUniverses.CodeUniverses.

Module BoundedSemanticProduct.
Definition decodedFiberF {n} (H D b x y : Fin n) : Formula n :=
  ex H (conj (applyValueF (fsucc H) (fsucc b) (fsucc x) fzero)
    (ex (fsucc H)
      (conj (applicationF (fsucc (fsucc D)) (fsucc fzero) fzero)
        (member (fsucc (fsucc y)) fzero)))).
Definition decoded_fiber H D b x y :=
  exists c, IN c H /\ EQ c (apply_set b x) /\
    exists K, IN K H /\ application D c K /\ IN y K.

Lemma decoded_fiber_formula_correct {n} (r : Fin n -> Ens) H D b x y :
  IN (r b) (global_graph_bound (r H)) ->
  (holds (decodedFiberF H D b x y) r <->
    decoded_fiber (r H) (r D) (r b) (r x) (r y)).
Proof.
  intro Hb; unfold decodedFiberF, decoded_fiber; cbn [holds].
  assert (E : forall c,
    holds (applyValueF (fsucc H) (fsucc b) (fsucc x) fzero) (fin_match c r) <->
    EQ c (apply_set (r b) (r x))).
  { intro c; apply (apply_value_formula_correct (fin_match c r)
      (fsucc H) (fsucc b) (fsucc x) fzero); intros z Hz.
    exact (proj2 (Couple_Prod_IN (r H) (r H) (r x) z
      (IN_Power_INC _ _ Hb _ Hz))). }
  setoid_rewrite E; setoid_rewrite application_correct; reflexivity.
Qed.

Definition functionF {n} (H D A b F g : Fin n) : Formula n :=
  conj (member g F)
    (conj (totalF A H g)
      (conj
        (all H (all (fsucc H)
          (impl (applicationF (fsucc (fsucc g)) (fsucc fzero) fzero)
            (conj (member (fsucc fzero) (fsucc (fsucc A)))
              (decodedFiberF (fsucc (fsucc H)) (fsucc (fsucc D))
                (fsucc (fsucc b)) (fsucc fzero) fzero)))))
        (uniqueF H H g))).
Definition bounded_function H D A b F g :=
  IN g F /\
  (forall x, IN x A -> exists y, IN y H /\ application g x y) /\
  (forall x, IN x H -> forall y, IN y H -> application g x y ->
    IN x A /\ decoded_fiber H D b x y) /\
  (forall x, IN x H -> forall y, IN y H -> forall z, IN z H ->
    application g x y -> application g x z -> EQ y z).

Lemma function_formula_correct {n} (r : Fin n -> Ens) H D A b F g :
  IN (r b) (global_graph_bound (r H)) ->
  (holds (functionF H D A b F g) r <->
    bounded_function (r H) (r D) (r A) (r b) (r F) (r g)).
Proof.
  intro Hb; unfold functionF, totalF, uniqueF, bounded_function; cbn [holds].
  setoid_rewrite application_correct.
  assert (E : forall x y,
    holds (decodedFiberF (fsucc (fsucc H)) (fsucc (fsucc D))
      (fsucc (fsucc b)) (fsucc fzero) fzero) (fin_match y (fin_match x r)) <->
    decoded_fiber (r H) (r D) (r b) x y).
  { intros x y; apply decoded_fiber_formula_correct; exact Hb. }
  setoid_rewrite E; reflexivity.
Qed.

(** P is exactly the subset of the fixed graph bound satisfying the laws.
    Neither a meta-level predicate atom nor unbounded quantification occurs. *)
Definition productF {n} (H D A b F P : Fin n) : Formula n :=
  conj (all P (member fzero (fsucc F)))
    (all F
      (conj
        (impl (member fzero (fsucc P))
          (functionF (fsucc H) (fsucc D) (fsucc A) (fsucc b) (fsucc F) fzero))
        (impl (functionF (fsucc H) (fsucc D) (fsucc A) (fsucc b) (fsucc F) fzero)
          (member fzero (fsucc P))))).

Section Correctness.
Variables W H : Ens.
Hypothesis HW : transitive_set W.
Hypothesis HO : INC omega_codes W.
Hypothesis HH : tower_envelope W H.

Lemma decoded_fiber_correct b x y : IN (apply_set b x) omega_codes ->
  (decoded_fiber H (bounded_decoder H) b x y <-> IN y (decode (apply_set b x))).
Proof.
  intro Hc; split.
  - intros [c [HcH [Ec [K [HK [HD Hy]]]]]].
    apply (bounded_decoder_application W H HW HO HH) in HD as [_ EK].
    eapply IN_sound_right; [|exact Hy].
    eapply EQ_tran; [exact EK |apply decoding_extensional; exact Ec].
  - intro Hy; exists (apply_set b x); split.
    + apply (omega_subset_envelope W H HO HH); exact Hc.
    + split; [apply EQ_refl |]. exists (decode (apply_set b x)); split.
      * apply (decoder_value_bound W H HO HH); exact Hc.
      * split; [|exact Hy]. apply (bounded_decoder_application W H HW HO HH).
        split; [exact Hc |apply EQ_refl].
Qed.

Lemma decoded_family_bound b x : IN (apply_set b x) omega_codes ->
  INC (decode (apply_set b x)) H.
Proof.
  intro Hc; apply (envelope_transitive W H HW HH).
  apply (decoder_value_bound W H HO HH); exact Hc.
Qed.

Lemma product_graph_bound A b g : INC A H ->
  (forall x, IN x A -> IN (apply_set b x) omega_codes) ->
  IN g (dependent_product A (fun x => decode (apply_set b x))) ->
  IN g (global_graph_bound H).
Proof.
  intros HA Hb Hg; apply INC_IN_Power; intros e He.
  destruct (dependent_product_pair _ _ g e Hg He) as [x [y [E [Hx Hxy]]]].
  eapply IN_sound_left; [exact E |]. apply Couple_IN_Prod; [apply HA; exact Hx |].
  apply (decoded_family_bound b x (Hb x Hx)).
  exact (proj2 (proj1 (proj2 (dependent_product_elimination _ _ _ Hg)) x y Hxy)).
Qed.

Theorem bounded_function_correct A b g : INC A H ->
  (forall x, IN x A -> IN (apply_set b x) omega_codes) ->
  (bounded_function H (bounded_decoder H) A b (global_graph_bound H) g <->
    IN g (dependent_product A (fun x => decode (apply_set b x)))).
Proof.
  intros HA Hb; split.
  - intros [Hg [HT [HB HU]]].
    assert (GL : function_laws A (fun x => decode (apply_set b x)) g).
    { split.
      - intros x Hx; destruct (HT x Hx) as [y [_ Hy]]; exists y; exact Hy.
      - split.
        + intros x y Hxy; destruct (Couple_Prod_IN H H x y
            (IN_Power_INC _ _ Hg _ Hxy)) as [Hx Hy].
          destruct (HB x Hx y Hy Hxy) as [HxA HyB]; split; [exact HxA |].
          apply (decoded_fiber_correct b x y (Hb x HxA)); exact HyB.
        + intros x y z Hxy Hxz.
          destruct (Couple_Prod_IN H H x y (IN_Power_INC _ _ Hg _ Hxy)) as [Hx Hy].
          destruct (Couple_Prod_IN H H x z (IN_Power_INC _ _ Hg _ Hxz)) as [_ Hz].
          exact (HU x Hx y Hy z Hz Hxy Hxz). }
    unfold dependent_product; apply IN_P_Comp.
    + intros u v Hu E; exact (function_laws_extensional _ _ u v Hu E).
    + apply INC_IN_Power; intros e He.
      destruct (IN_Prod_EXType H H e (IN_Power_INC _ _ Hg e He)) as [x [y E]].
      assert (Hxy : application g x y).
      { eapply IN_sound_left; [apply EQ_sym; exact E |exact He]. }
      destruct (proj1 (proj2 GL) x y Hxy) as [Hx Hy].
      eapply IN_sound_left; [exact E |]. apply Couple_IN_Prod; [exact Hx |].
      apply (IN_Union (family_range A (fun x => decode (apply_set b x)))
        (decode (apply_set b x)) y); [|exact Hy].
      destruct (IN_EXType A x Hx) as [i Ei]; exists i.
      apply decoding_extensional, apply_set_extensional; [apply EQ_refl |exact Ei].
    + exact GL.
  - intro Hg; pose proof (dependent_product_elimination _ _ _ Hg) as [HT [HB HU]].
    split; [apply product_graph_bound with (A := A) (b := b); assumption |].
    split.
    + intros x Hx; destruct (HT x Hx) as [y Hy]; exists y; split; [|exact Hy].
      apply (decoded_family_bound b x (Hb x Hx)); exact (proj2 (HB x y Hy)).
    + split.
      * intros x Hx y Hy Hxy; destruct (HB x y Hxy) as [HxA HyB]; split; [exact HxA |].
        apply (decoded_fiber_correct b x y (Hb x HxA)); exact HyB.
      * intros x Hx y Hy z Hz Hxy Hxz; exact (HU x y z Hxy Hxz).
Qed.

Theorem product_formula_correct {n} (r : Fin n -> Ens) h d a b f p :
  r h = H -> r d = bounded_decoder H -> r f = global_graph_bound H ->
  IN (r b) (global_graph_bound H) -> INC (r a) H ->
  (forall x, IN x (r a) -> IN (apply_set (r b) x) omega_codes) ->
  (holds (productF h d a b f p) r <->
    EQ (r p) (dependent_product (r a) (fun x => decode (apply_set (r b) x)))).
Proof.
  intros Eh Ed Ef Hb HA HB; unfold productF; cbn [holds].
  assert (E : forall g,
    holds (functionF (fsucc h) (fsucc d) (fsucc a) (fsucc b) (fsucc f) fzero)
      (fin_match g r) <->
    IN g (dependent_product (r a) (fun x => decode (apply_set (r b) x)))).
  { intro g; rewrite function_formula_correct.
    - change (bounded_function (r h) (r d) (r a) (r b) (r f) g <->
        IN g (dependent_product (r a) (fun x => decode (apply_set (r b) x)))).
      rewrite Eh, Ed, Ef; apply bounded_function_correct; assumption.
    - change (IN (r b) (global_graph_bound (r h))); rewrite Eh; exact Hb. }
  setoid_rewrite E; cbn; rewrite Ef; split.
  - intros [HP HE]; apply INC_EQ.
    + intros g Hg; apply (proj1 (HE g (HP g Hg))); exact Hg.
    + intros g Hg; apply (proj2 (HE g (product_graph_bound (r a) (r b) g HA HB Hg))); exact Hg.
  - intro EP; split.
    + intros g Hg; apply (product_graph_bound (r a) (r b) g HA HB).
      eapply IN_sound_right; [exact EP |exact Hg].
    + intros g Hg; split; intro Hgp.
      * eapply IN_sound_right; [exact EP |exact Hgp].
      * eapply IN_sound_right; [apply EQ_sym; exact EP |exact Hgp].
Qed.

Definition product_env a b P := fin_match H (fin_match (bounded_decoder H)
  (fin_match (decode a) (fin_match b (fin_match (global_graph_bound H)
    (fin_match P (fun i : Fin 0 => match i with end)))))).
Definition product_certificate : Formula 6 := productF fzero (fsucc fzero)
  (fsucc (fsucc fzero)) (fsucc (fsucc (fsucc fzero)))
  (fsucc (fsucc (fsucc (fsucc fzero)))) (fsucc (fsucc (fsucc (fsucc (fsucc fzero))))).

Theorem semantic_function_set_formula_correct m n a b P :
  IN a (U m) -> IN b (global_graph_bound H) ->
  (forall x, IN x (decode a) -> IN (apply_set b x) (U n)) ->
  (holds product_certificate (product_env a b P) <->
    EQ P (semantic_function_set a (apply_set b))).
Proof.
  intros Ha Hb HB; apply product_formula_correct; try reflexivity; [exact Hb | |].
  - apply (envelope_transitive W H HW HH), (envelope_decode W H m a HO HH Ha).
  - intros x Hx; eapply IN_sound_right; [apply EQ_sym, omega_codes_all_codes |].
    apply (universe_in_all_codes n), HB; exact Hx.
Qed.
End Correctness.

Print Assumptions decoded_fiber_formula_correct.
Print Assumptions function_formula_correct.
Print Assumptions bounded_function_correct.
Print Assumptions product_formula_correct.
Print Assumptions semantic_function_set_formula_correct.
End BoundedSemanticProduct.
