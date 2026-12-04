(** Positive bounded least closure in the ORIGINAL material BZC calculus.
    This translates deductions, not Ens truth or semantic completeness. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialCartesian
  BoundedClosure.

Module MaterialClosure.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module BC := BoundedClosure.BoundedClosure.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs
  MaterialCartesian.MaterialCartesian.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).

Definition ruleF {k n} (p : BC.Rule k) (f : Fin k -> Fin n) (R : Fin n) :=
  embed_bounded (BC.rule_formula p f R).

Lemma rule_parameter_ext {k} (p : BC.Rule k) :
  forall n (f g : Fin k -> Fin n) R,
  (forall i, f i = g i) -> ruleF p f R = ruleF p g R.
Proof.
  unfold ruleF; induction p; intros m f g R E; cbn [BC.rule_formula embed_bounded].
  - rewrite !embed_rename; apply rename_ext; exact E.
  - rewrite E; reflexivity.
  - rewrite (IHp1 m f g R E), (IHp2 m f g R E); reflexivity.
  - rewrite (IHp1 m f g R E), (IHp2 m f g R E); reflexivity.
  - rewrite !embed_rename, (IHp m f g R E).
    f_equal; apply rename_ext; exact E.
  - rewrite E; f_equal; f_equal; apply IHp; intro i;
      dependent elimination i as [fzero |fsucc i]; [reflexivity |]; cbn; rewrite E; reflexivity.
  - rewrite E; f_equal; f_equal; apply IHp; intro i;
      dependent elimination i as [fzero |fsucc i]; [reflexivity |]; cbn; rewrite E; reflexivity.
Qed.

Lemma rule_rename {k} (p : BC.Rule k) :
  forall n m (f : Fin k -> Fin n) R (h : Fin n -> Fin m),
  rename h (ruleF p f R) = ruleF p (fun i => h (f i)) (h R).
Proof.
  unfold ruleF; induction p; intros m l f R h; cbn [BC.rule_formula embed_bounded rename].
  - rewrite !embed_rename, rename_comp; reflexivity.
  - reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite IHp1, IHp2; reflexivity.
  - rewrite !embed_rename, rename_comp, IHp; reflexivity.
  - rewrite IHp; f_equal; f_equal; apply rule_parameter_ext; intro i;
      dependent elimination i; reflexivity.
  - rewrite IHp; f_equal; f_equal; apply rule_parameter_ext; intro i;
      dependent elimination i; reflexivity.
Qed.

Lemma rule_instantiate {k n} p (f : Fin k -> Fin n) R x :
  instantiate (ruleF p (weak f) (fsucc R)) x = ruleF p (fin_match x f) R.
Proof.
  unfold instantiate; rewrite rule_rename; apply rule_parameter_ext; intro i;
    dependent elimination i; reflexivity.
Qed.

Lemma subset_member n C (R T j : Fin n) :
  derives Z.BZC n C (Z.subsetF R T) -> derives Z.BZC n C (member j R) ->
  derives Z.BZC n C (member j T).
Proof. intros H Hj; exact (d_apply _ _ _ _ _ (d_specialize _ _ _ _ j H) Hj). Qed.

Lemma rule_every_apply k n C p (f : Fin k -> Fin n) b R x :
  derives Z.BZC n C (ruleF (BC.every b p) f R) ->
  derives Z.BZC n C (member x (f b)) ->
  derives Z.BZC n C (ruleF p (fin_match x f) R).
Proof.
  intros H HB; pose proof (d_specialize _ _ _ _ x H) as HS.
  change (derives Z.BZC n C
    (impl (member x (f b)) (instantiate (ruleF p (weak f) (fsucc R)) x))) in HS.
  rewrite rule_instantiate in HS; exact (d_apply _ _ _ _ _ HS HB).
Qed.

Theorem rule_monotone {k} (p : BC.Rule k) :
  forall n (f : Fin k -> Fin n) (R T : Fin n),
  derives Z.BZC n nil (impl (Z.subsetF R T) (impl (ruleF p f R) (ruleF p f T))).
Proof.
  induction p; intros m f R T; apply d_impl, d_impl.
  - mget.
  - eapply subset_member; mget.
  - apply d_and.
    + eapply d_apply;
        [eapply d_apply; [apply closed_in_context, IHp1 |mget] |mget].
    + eapply d_apply;
        [eapply d_apply; [apply closed_in_context, IHp2 |mget] |mget].
  - lazymatch goal with |- derives ?Th ?s ?C _ =>
      assert (HD : derives Th s C (disj (ruleF p1 f R) (ruleF p2 f R))) by mget
    end.
    eapply d_or_elim; [exact HD |apply d_or_left |apply d_or_right].
    + eapply d_apply;
        [eapply d_apply; [apply closed_in_context, IHp1 |mget] |mget].
    + eapply d_apply;
        [eapply d_apply; [apply closed_in_context, IHp2 |mget] |mget].
  - apply d_impl; eapply d_apply.
    + eapply d_apply; [apply closed_in_context, IHp |mget].
    + eapply d_apply; mget.
  - apply d_all, d_impl.
    cbn [List.map]; unfold shift; rewrite rule_rename.
    eapply d_apply.
    + eapply d_apply; [apply closed_in_context, IHp |mget].
    + eapply rule_every_apply; mget.
  - lazymatch goal with |- derives ?Th ?s ?C _ =>
      assert (HE : derives Th s C (ruleF (BC.some bound p) f R)) by mget
    end.
    eapply d_exists_elim; [exact HE |].
    apply exists_shift_intro.
    lazymatch goal with |- derives ?Th ?s ?C _ =>
      change (derives Th s C
        (conj (member v0 (fsucc (f bound))) (ruleF p (weak f) (fsucc T))))
    end.
    apply d_and; [mget |].
    eapply d_apply.
    + eapply d_apply; [apply closed_in_context, IHp |mget].
    + mget.
Qed.

Definition closedF {k n} (p : BC.Rule (S k)) (f : Fin k -> Fin n) (J R : Fin n) :=
  embed_bounded (BC.closed_formula p f J R).
Lemma closed_rename {k n m} p (f : Fin k -> Fin n) J R (h : Fin n -> Fin m) :
  rename h (closedF p f J R) = closedF p (fun i => h (f i)) (h J) (h R).
Proof.
  unfold closedF, BC.closed_formula; cbn [embed_bounded rename].
  fold (ruleF p (weak f) (fsucc R)).
  rewrite rule_rename.
  do 3 f_equal; apply rule_parameter_ext; intro i;
    dependent elimination i; reflexivity.
Qed.
Lemma closed_apply k n C p (f : Fin k -> Fin n) J R j :
  derives Z.BZC n C (closedF p f J R) -> derives Z.BZC n C (member j J) ->
  derives Z.BZC n C (ruleF p (fin_match j f) R) -> derives Z.BZC n C (member j R).
Proof.
  intros HC HJ HR; pose proof (d_specialize _ _ _ _ j HC) as HS.
  change (derives Z.BZC n C (impl (member j J)
    (impl (instantiate (ruleF p (weak f) (fsucc R)) j) (member j R)))) in HS.
  rewrite rule_instantiate in HS; exact (d_apply _ _ _ _ _ (d_apply _ _ _ _ _ HS HJ) HR).
Qed.

Definition least_testF {k n} p (f : Fin k -> Fin n) (J Q j : Fin n) :=
  all (impl (member v0 (fsucc Q))
    (impl (closedF p (fun i => fsucc (f i)) (fsucc J) v0) (member (fsucc j) v0))).
Definition leastF {k n} p (f : Fin k -> Fin n) (J Q D : Fin n) :=
  all (iffF (member v0 (fsucc D))
    (conj (member v0 (fsucc J))
      (least_testF p (fun i => fsucc (f i)) (fsucc J) (fsucc Q) v0))).

Lemma least_test_rename {k n m} p (f : Fin k -> Fin n) J Q j (h : Fin n -> Fin m) :
  rename h (least_testF p f J Q j) =
  least_testF p (fun i => h (f i)) (h J) (h Q) (h j).
Proof. unfold least_testF; cbn [rename]; rewrite closed_rename; reflexivity. Qed.
Lemma least_rename {k n m} p (f : Fin k -> Fin n) J Q D (h : Fin n -> Fin m) :
  rename h (leastF p f J Q D) =
  leastF p (fun i => h (f i)) (h J) (h Q) (h D).
Proof. unfold leastF; cbn [rename iffF]; rewrite least_test_rename; reflexivity. Qed.

(** Literal renaming of the EXISTING least_formula, not a new comprehension
    schema. Q is supplied here and will be obtained from Power Set below. *)
Definition least_predicate {k n} p (f : Fin k -> Fin n) (J Q : Fin n) :=
  rename_formula (fin_match v0 (fin_match (fsucc J)
    (fin_match (fsucc Q) (fun i => fsucc (f i))))) (BC.least_formula p).
Lemma least_predicate_embeds {k n} p (f : Fin k -> Fin n) J Q :
  embed_bounded (least_predicate p f J Q) =
  least_testF p (fun i => fsucc (f i)) (fsucc J) (fsucc Q) v0.
Proof.
  unfold least_predicate; rewrite embed_rename.
  unfold BC.least_formula, least_testF; cbn [embed_bounded rename].
  fold (closedF p (fun i => fsucc (fsucc (fsucc (fsucc i))))
    (fsucc (fsucc v0)) v0).
  rewrite closed_rename; reflexivity.
Qed.

Theorem least_exists k n p (f : Fin k -> Fin n) (J Q : Fin n) :
  derives Z.BZC n nil
    (ex (leastF p (fun i => fsucc (f i)) (fsucc J) (fsucc Q) v0)).
Proof.
  pose proof (d_axiom Z.BZC n nil _
    (Z.bzc_zermelo n _ (Z.bz_separation n J (least_predicate p f J Q)))) as H.
  unfold bounded_separation in H; rewrite least_predicate_embeds in H.
  unfold leastF; cbn [rename iffF] in H; rewrite least_test_rename in H; exact H.
Qed.

Lemma least_member k n C p (f : Fin k -> Fin n) (J Q D j : Fin n) :
  derives Z.BZC n C (leastF p f J Q D) -> derives Z.BZC n C (member j D) ->
  derives Z.BZC n C (conj (member j J) (least_testF p f J Q j)).
Proof.
  intros HD Hj; pose proof (d_specialize _ _ _ _ j HD) as HS.
  unfold instantiate in HS; cbn [rename iffF] in HS; rewrite least_test_rename in HS.
  exact (d_apply _ _ _ _ _ (d_and_left _ _ _ _ _ HS) Hj).
Qed.
Lemma least_intro k n C p (f : Fin k -> Fin n) (J Q D j : Fin n) :
  derives Z.BZC n C (leastF p f J Q D) -> derives Z.BZC n C (member j J) ->
  derives Z.BZC n C (least_testF p f J Q j) -> derives Z.BZC n C (member j D).
Proof.
  intros HD HJ HT; pose proof (d_specialize _ _ _ _ j HD) as HS.
  unfold instantiate in HS; cbn [rename iffF] in HS; rewrite least_test_rename in HS.
  exact (d_apply _ _ _ _ _ (d_and_right _ _ _ _ _ HS) (d_and _ _ _ _ _ HJ HT)).
Qed.
Lemma least_test_apply k n C p (f : Fin k -> Fin n) (J Q j R : Fin n) :
  derives Z.BZC n C (least_testF p f J Q j) -> derives Z.BZC n C (member R Q) ->
  derives Z.BZC n C (closedF p f J R) -> derives Z.BZC n C (member j R).
Proof.
  intros HT HR HC; pose proof (d_specialize _ _ _ _ R HT) as HS.
  unfold instantiate in HS; cbn [rename] in HS; rewrite closed_rename in HS.
  exact (d_apply _ _ _ _ _ (d_apply _ _ _ _ _ HS HR) HC).
Qed.
Lemma power_subset n C (Q J R : Fin n) :
  derives Z.BZC n C (Z.powerF Q J) -> derives Z.BZC n C (member R Q) ->
  derives Z.BZC n C (Z.subsetF R J).
Proof.
  intros HQ HR; exact (d_apply _ _ _ _ _
    (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ R HQ)) HR).
Qed.

Theorem least_bound k n p (f : Fin k -> Fin n) (J Q D : Fin n) :
  derives Z.BZC n nil (impl (leastF p f J Q D) (Z.subsetF D J)).
Proof.
  apply d_impl, d_all, d_impl; cbn [List.map]; unfold shift; rewrite least_rename.
  eapply d_and_left, least_member; mget.
Qed.

Theorem least_minimal k n p (f : Fin k -> Fin n) (J Q D R : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q J) (impl (leastF p f J Q D)
    (impl (Z.subsetF R J) (impl (closedF p f J R) (Z.subsetF D R))))).
Proof.
  apply d_impl, d_impl, d_impl, d_impl, d_all, d_impl.
  cbn [List.map]; unfold shift; rewrite least_rename, closed_rename.
  eapply least_test_apply.
  - eapply d_and_right, least_member; mget.
  - eapply power_intro; mget.
  - mget.
Qed.

Theorem least_closed k n p (f : Fin k -> Fin n) (J Q D : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q J) (impl (leastF p f J Q D) (closedF p f J D))).
Proof.
  apply d_impl, d_impl, d_all, d_impl, d_impl.
  cbn [List.map]; unfold shift; rewrite least_rename.
  eapply least_intro; [mget |mget |].
  apply d_all, d_impl, d_impl.
  cbn [List.map]; unfold shift; rewrite least_rename.
  eapply closed_apply; [mget |mget |].
  eapply d_apply.
  - eapply d_apply; [apply closed_in_context, rule_monotone |].
    eapply d_apply.
    + eapply d_apply.
      * eapply d_apply.
        -- eapply d_apply; [apply closed_in_context, least_minimal |mget].
        -- mget.
      * eapply power_subset; mget.
    + mget.
  - assert (E : rename fsucc (ruleF p (weak f) (fsucc D)) =
      ruleF p (fin_match v1 (fun i => fsucc (fsucc (f i)))) (fsucc (fsucc D))).
    { rewrite rule_rename; apply rule_parameter_ext; intro i;
        dependent elimination i; reflexivity. }
    rewrite <- E; mget.
Qed.

Definition advanceF {k n} p (f : Fin k -> Fin n) (J D F : Fin n) :=
  all (iffF (member v0 (fsucc F))
    (conj (member v0 (fsucc J)) (ruleF p (weak f) (fsucc D)))).
Lemma advance_rename {k n m} p (f : Fin k -> Fin n) J D F (h : Fin n -> Fin m) :
  rename h (advanceF p f J D F) =
  advanceF p (fun i => h (f i)) (h J) (h D) (h F).
Proof.
  unfold advanceF; cbn [rename iffF]; rewrite rule_rename.
  apply (f_equal (fun r => all (iffF (member v0 (fsucc (h F)))
    (conj (member v0 (fsucc (h J))) r)))).
  apply rule_parameter_ext; intro i; dependent elimination i; reflexivity.
Qed.
Theorem advance_exists k n p (f : Fin k -> Fin n) (J D : Fin n) :
  derives Z.BZC n nil
    (ex (advanceF p (fun i => fsucc (f i)) (fsucc J) (fsucc D) v0)).
Proof.
  pose proof (d_axiom Z.BZC n nil _ (Z.bzc_zermelo n _
    (Z.bz_separation n J (BC.rule_formula p (weak f) (fsucc D))))) as H.
  unfold bounded_separation in H.
  fold (ruleF p (weak f) (fsucc D)) in H; rewrite rule_rename in H.
  assert (E : ruleF p (fun i => weak fsucc (weak f i)) (fsucc (fsucc D)) =
    ruleF p (weak (fun i => fsucc (f i))) (fsucc (fsucc D))).
  { apply rule_parameter_ext; intro i; dependent elimination i; reflexivity. }
  change (derives Z.BZC n nil (ex (all (iffF (member v0 v1)
    (conj (member v0 (fsucc (fsucc J)))
      (ruleF p (fun i => weak fsucc (weak f i)) (fsucc (fsucc D)))))))) in H.
  rewrite E in H; exact H.
Qed.
Lemma advance_member k n C p (f : Fin k -> Fin n) (J D F j : Fin n) :
  derives Z.BZC n C (advanceF p f J D F) -> derives Z.BZC n C (member j F) ->
  derives Z.BZC n C (conj (member j J) (ruleF p (fin_match j f) D)).
Proof.
  intros HF Hj; pose proof (d_specialize _ _ _ _ j HF) as HS.
  change (derives Z.BZC n C (iffF (member j F)
    (conj (member j J) (instantiate (ruleF p (weak f) (fsucc D)) j)))) in HS.
  rewrite rule_instantiate in HS; exact (d_apply _ _ _ _ _ (d_and_left _ _ _ _ _ HS) Hj).
Qed.
Lemma advance_intro k n C p (f : Fin k -> Fin n) (J D F j : Fin n) :
  derives Z.BZC n C (advanceF p f J D F) -> derives Z.BZC n C (member j J) ->
  derives Z.BZC n C (ruleF p (fin_match j f) D) -> derives Z.BZC n C (member j F).
Proof.
  intros HF HJ HP; pose proof (d_specialize _ _ _ _ j HF) as HS.
  change (derives Z.BZC n C (iffF (member j F)
    (conj (member j J) (instantiate (ruleF p (weak f) (fsucc D)) j)))) in HS.
  rewrite rule_instantiate in HS.
  exact (d_apply _ _ _ _ _ (d_and_right _ _ _ _ _ HS) (d_and _ _ _ _ _ HJ HP)).
Qed.

Theorem advance_bound k n p (f : Fin k -> Fin n) (J D F : Fin n) :
  derives Z.BZC n nil (impl (advanceF p f J D F) (Z.subsetF F J)).
Proof.
  apply d_impl, d_all, d_impl; cbn [List.map]; unfold shift; rewrite advance_rename.
  eapply d_and_left, advance_member; mget.
Qed.
Theorem advance_least_bound k n p (f : Fin k -> Fin n) (J Q D F : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q J) (impl (leastF p f J Q D)
    (impl (advanceF p f J D F) (Z.subsetF F D)))).
Proof.
  apply d_impl, d_impl, d_impl, d_all, d_impl.
  cbn [List.map]; unfold shift; rewrite least_rename, advance_rename.
  lazymatch goal with |- derives ?Th ?s ?C _ =>
    assert (HE : derives Th s C (conj (member v0 (fsucc J))
      (ruleF p (weak f) (fsucc D)))) by (eapply advance_member; mget)
  end.
  eapply closed_apply.
  - eapply d_apply;
      [eapply d_apply; [apply closed_in_context, least_closed |mget] |mget].
  - mproject HE.
  - mproject HE.
Qed.
Theorem advance_closed k n p (f : Fin k -> Fin n) (J Q D F : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q J) (impl (leastF p f J Q D)
    (impl (advanceF p f J D F) (closedF p f J F)))).
Proof.
  apply d_impl, d_impl, d_impl, d_all, d_impl, d_impl.
  cbn [List.map]; unfold shift; rewrite least_rename, advance_rename.
  eapply advance_intro; [mget |mget |].
  eapply d_apply.
  - eapply d_apply; [apply closed_in_context, rule_monotone |].
    eapply d_apply.
    + eapply d_apply.
      * eapply d_apply; [apply closed_in_context, advance_least_bound |mget].
      * mget.
    + mget.
  - mget.
Qed.

Theorem least_fixed_point k n p (f : Fin k -> Fin n) (J Q D : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q J) (impl (leastF p f J Q D) (advanceF p f J D D))).
Proof.
  apply d_impl, d_impl.
  eapply d_exists_elim; [apply closed_in_context, (advance_exists k n p f J D) |].
  cbn [List.map]; unfold shift; rewrite advance_rename, least_rename.
  apply d_all, d_and; apply d_impl.
  all: cbn [List.map]; unfold shift; rewrite advance_rename, least_rename.
  - eapply advance_member.
    + mget.
    + eapply subset_member.
      * eapply d_apply.
        -- eapply d_apply.
           ++ eapply d_apply.
              ** eapply d_apply; [apply closed_in_context, least_minimal |mget].
              ** mget.
           ++ eapply d_apply; [apply closed_in_context, advance_bound |mget].
        -- eapply d_apply.
           ++ eapply d_apply.
              ** eapply d_apply; [apply closed_in_context, advance_closed |mget].
              ** mget.
           ++ mget.
      * mget.
  - eapply closed_apply.
    + eapply d_apply;
        [eapply d_apply; [apply closed_in_context, least_closed |mget] |mget].
    + mget.
    + mget.
Qed.

Print Assumptions rule_monotone.
Print Assumptions least_exists.
Print Assumptions least_bound.
Print Assumptions least_minimal.
Print Assumptions least_closed.
Print Assumptions advance_exists.
Print Assumptions advance_bound.
Print Assumptions advance_least_bound.
Print Assumptions advance_closed.
Print Assumptions least_fixed_point.
End MaterialClosure.
