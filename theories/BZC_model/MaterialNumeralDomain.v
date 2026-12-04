(** Internal bounded singleton iteration domain. The seed and ambient
    closure are explicit; the least domain and its induction are derived.
    No native natural-number induction or Choice supplies a deduction. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialClosure
  MaterialClosureInduction MaterialSortDenotation.

Module MaterialNumeralDomain.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module MC := MaterialClosure.MaterialClosure.
Module BC := MC.BC.
Module MI := MaterialClosureInduction.MaterialClosureInduction.
Module SD := MaterialSortDenotation.MaterialSortDenotation.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MC.
Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Definition up2 {n} (i : Fin n) := fsucc (fsucc i).

Definition parameters {n} (H z : Fin n) : Fin 2 -> Fin n :=
  fin_match H (fin_match z (fun i : Fin 0 => match i with end)).
Definition numeralStep : BC.Rule 3 :=
  BC.either (BC.guard (Bounded.equal v0 v2))
    (BC.some v1 (BC.both (BC.recursive v0)
      (BC.guard (Bounded.singletonF v1 v0)))).
Definition numeralsF {n} (H Q z O : Fin n) :=
  leastF numeralStep (parameters H z) H Q O.
Definition successorClosedF {n} (H R : Fin n) :=
  all (impl (member v0 (fsucc R))
    (all (impl (member v0 (up2 H))
      (impl (singletonF v0 v1) (member v0 (up2 R)))))).

Lemma numerals_rename {n m} (H Q z O : Fin n) (f : Fin n -> Fin m) :
  rename f (numeralsF H Q z O) = numeralsF (f H) (f Q) (f z) (f O).
Proof. reflexivity. Qed.
Lemma successor_closed_rename {n m} (H R : Fin n) (f : Fin n -> Fin m) :
  rename f (successorClosedF H R) = successorClosedF (f H) (f R).
Proof. reflexivity. Qed.

Theorem numeral_domain_exists n (H Q z : Fin n) :
  derives Z.BZC n nil (ex (numeralsF (fsucc H) (fsucc Q) (fsucc z) v0)).
Proof. apply (least_exists 2 n numeralStep (parameters H z) H Q). Qed.

Lemma numeral_bound n D (H Q z O x : Fin n) :
  derives Z.BZC n D (numeralsF H Q z O) -> derives Z.BZC n D (member x O) ->
  derives Z.BZC n D (member x H).
Proof. intros HN HX; eapply d_and_left, least_member; [exact HN |exact HX]. Qed.

Theorem numeral_zero n (H Q z O : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q H) (impl (numeralsF H Q z O)
    (impl (member z H) (member z O)))).
Proof.
  do 3 apply d_impl; eapply closed_apply with
    (p := numeralStep) (f := parameters H z) (J := H).
  - eapply d_apply; [eapply d_apply;
      [apply closed_in_context, least_closed |mnth 2] |mnth 1].
  - mhead.
  - apply d_or_left, d_reflexivity.
Qed.

Theorem numeral_successor n (H Q z O x y : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q H) (impl (numeralsF H Q z O)
    (impl (member x O) (impl (member y H)
      (impl (singletonF y x) (member y O)))))).
Proof.
  do 5 apply d_impl; eapply closed_apply with
    (p := numeralStep) (f := parameters H z) (J := H).
  - eapply d_apply; [eapply d_apply;
      [apply closed_in_context, least_closed |mnth 4] |mnth 3].
  - mnth 1.
  - apply d_or_right, (d_exists _ _ _ _ x); cbn [instantiate rename].
    apply d_and.
    + eapply numeral_bound; [mnth 3 |mnth 2].
    + apply d_and; [mnth 2 |mhead].
Qed.

Theorem numeral_singleton_closed n (H Q z O : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q H) (impl (numeralsF H Q z O)
    (impl (SD.singletonClosedF H) (SD.singletonClosedF O)))).
Proof.
  do 3 apply d_impl; apply d_all, d_impl.
  cbn [List.map]; unfold shift; rewrite numerals_rename, SD.singleton_closed_rename.
  eapply d_exists_elim.
  - eapply SD.singleton_closed_apply; [mnth 1 |].
    eapply numeral_bound; [mnth 2 |mhead].
  - cbn [List.map]; unfold shift; cbn [rename]; rewrite numerals_rename.
    apply (d_exists _ _ _ _ v0); cbn [instantiate rename].
    apply d_and; [|mhead].
    eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (numeral_successor _
        (up2 H) (up2 Q) (up2 z) (up2 O) v1 v0)
      |mnth 4] |mnth 3] |mnth 1] |mhead] |mhead].
Qed.

(** A subset closed at the seed and under singletons contains the domain.
    This is an internal induction rule, not a metatheoretic omega axiom. *)
Theorem numeral_subset_induction n (H Q z O R : Fin n) :
  derives Z.BZC n nil (impl (Z.powerF Q H) (impl (numeralsF H Q z O)
    (impl (Z.subsetF R H) (impl (member z R)
      (impl (successorClosedF H R) (Z.subsetF O R)))))).
Proof.
  do 5 apply d_impl.
  eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
    [apply closed_in_context, (least_minimal 2 n numeralStep (parameters H z) H Q O R)
    |mnth 4] |mnth 3] |mnth 2] |].
  apply d_all, d_impl, d_impl.
  cbn [List.map]; unfold shift; rewrite successor_closed_rename.
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (HC : derives Th s D (disj (equal v0 (fsucc z))
      (ex (conj (member v0 (up2 H))
        (conj (member v0 (up2 R)) (singletonF v1 v0)))))) by mhead
  end.
  eapply d_or_elim; [exact HC | |].
  - eapply member_element_transport; [apply equality_symmetric; mhead |mnth 4].
  - eapply d_exists_elim; [mhead |].
    cbn [List.map]; unfold shift; rewrite successor_closed_rename.
    lazymatch goal with |- derives ?Th ?s ?D _ =>
      assert (HS : derives Th s D (successorClosedF (up2 H) (up2 R))) by mnth 4
    end.
    pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ v0 HS)
      ltac:(mhead)) as H1.
    pose proof (d_specialize _ _ _ _ v1 H1) as H2.
    eapply d_apply; [eapply d_apply; [exact H2 |mnth 3] |mhead].
Qed.

Print Assumptions numeral_domain_exists.
Print Assumptions numeral_zero.
Print Assumptions numeral_successor.
Print Assumptions numeral_singleton_closed.
Print Assumptions numeral_subset_induction.

(** Parameterized bounded predicates keep the predicate independent of its
    separated subset, and avoid an unbounded Separation/induction schema. *)
Definition unaryF {k n} (q : Bounded.Formula (S k)) (f : Fin k -> Fin n) x :=
  rename (fin_match x f) (embed_bounded q).
Lemma unary_rename {k n m} q (f : Fin k -> Fin n) x (h : Fin n -> Fin m) :
  rename h (unaryF q f x) = unaryF q (fun i => h (f i)) (h x).
Proof.
  unfold unaryF; rewrite rename_comp; apply rename_ext; intro i;
    dependent elimination i; reflexivity.
Qed.
Definition predicateSubsetF {k n} q (f : Fin k -> Fin n) H R :=
  all (iffF (member v0 (fsucc R))
    (conj (member v0 (fsucc H)) (unaryF q (fun i => fsucc (f i)) v0))).
Definition predicateClosedF {k n} q (f : Fin k -> Fin n) H :=
  all (impl (member v0 (fsucc H))
    (impl (unaryF q (fun i => fsucc (f i)) v0)
      (all (impl (member v0 (up2 H))
        (impl (singletonF v0 v1) (unaryF q (fun i => up2 (f i)) v0)))))).
Definition predicateOnF {k n} q (f : Fin k -> Fin n) O :=
  all (impl (member v0 (fsucc O)) (unaryF q (fun i => fsucc (f i)) v0)).
Lemma predicate_subset_rename {k n m} q (f : Fin k -> Fin n) H R (h : Fin n -> Fin m) :
  rename h (predicateSubsetF q f H R) =
    predicateSubsetF q (fun i => h (f i)) (h H) (h R).
Proof. unfold predicateSubsetF; cbn [rename iffF]; rewrite unary_rename; reflexivity. Qed.
Lemma predicate_closed_rename {k n m} q (f : Fin k -> Fin n) H (h : Fin n -> Fin m) :
  rename h (predicateClosedF q f H) = predicateClosedF q (fun i => h (f i)) (h H).
Proof. unfold predicateClosedF; cbn [rename]; rewrite !unary_rename; reflexivity. Qed.
Lemma predicate_on_rename {k n m} q (f : Fin k -> Fin n) O (h : Fin n -> Fin m) :
  rename h (predicateOnF q f O) = predicateOnF q (fun i => h (f i)) (h O).
Proof. unfold predicateOnF; cbn [rename]; rewrite unary_rename; reflexivity. Qed.

Theorem predicate_subset_exists k n q (f : Fin k -> Fin n) H :
  derives Z.BZC n nil (ex (predicateSubsetF q (fun i => fsucc (f i)) (fsucc H) v0)).
Proof.
  pose proof (d_axiom Z.BZC n nil _ (Z.bzc_zermelo n _
    (Z.bz_separation n H (rename_formula (weak f) q)))) as HP.
  unfold bounded_separation in HP; rewrite embed_rename, rename_comp in HP.
  assert (E : rename (fun i => weak fsucc (weak f i)) (embed_bounded q) =
    unaryF q (fun i => up2 (f i)) v0).
  { unfold unaryF; apply rename_ext; intro i; dependent elimination i; reflexivity. }
  rewrite E in HP; exact HP.
Qed.

Lemma predicate_subset_member k n D q (f : Fin k -> Fin n) H R x :
  derives Z.BZC n D (predicateSubsetF q f H R) -> derives Z.BZC n D (member x R) ->
  derives Z.BZC n D (conj (member x H) (unaryF q f x)).
Proof.
  intros HP HX; pose proof (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ x HP)) as HS.
  unfold instantiate in HS; cbn [rename] in HS; rewrite unary_rename in HS.
  exact (d_apply _ _ _ _ _ HS HX).
Qed.
Lemma predicate_subset_intro k n D q (f : Fin k -> Fin n) H R x :
  derives Z.BZC n D (predicateSubsetF q f H R) -> derives Z.BZC n D (member x H) ->
  derives Z.BZC n D (unaryF q f x) -> derives Z.BZC n D (member x R).
Proof.
  intros HP HX HQ; pose proof (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ x HP)) as HS.
  unfold instantiate in HS; cbn [rename] in HS; rewrite unary_rename in HS.
  exact (d_apply _ _ _ _ _ HS (d_and _ _ _ _ _ HX HQ)).
Qed.
Lemma predicate_closed_apply k n D q (f : Fin k -> Fin n) H x y :
  derives Z.BZC n D (predicateClosedF q f H) -> derives Z.BZC n D (member x H) ->
  derives Z.BZC n D (unaryF q f x) -> derives Z.BZC n D (member y H) ->
  derives Z.BZC n D (singletonF y x) -> derives Z.BZC n D (unaryF q f y).
Proof.
  intros HC HX HQ HY HS; pose proof (d_specialize _ _ _ _ x HC) as H1.
  unfold instantiate in H1; cbn [rename] in H1; rewrite !unary_rename in H1.
  pose proof (d_specialize _ _ _ _ y
    (d_apply _ _ _ _ _ (d_apply _ _ _ _ _ H1 HX) HQ)) as H2.
  unfold instantiate in H2; cbn [rename] in H2; rewrite unary_rename in H2.
  exact (d_apply _ _ _ _ _ (d_apply _ _ _ _ _ H2 HY) HS).
Qed.

Theorem numeral_bounded_induction k n q (f : Fin k -> Fin n) H Q z O :
  derives Z.BZC n nil (impl (Z.powerF Q H) (impl (numeralsF H Q z O)
    (impl (member z H) (impl (unaryF q f z)
      (impl (predicateClosedF q f H) (predicateOnF q f O)))))).
Proof.
  do 5 apply d_impl.
  eapply d_exists_elim; [apply closed_in_context, (predicate_subset_exists k n q f H) |].
  cbn [List.map]; unfold shift; rewrite numerals_rename, unary_rename,
    predicate_closed_rename, predicate_on_rename.
  lazymatch goal with |- derives ?Th ?s ?D _ =>
    assert (HB : derives Th s D (Z.subsetF (fsucc O) v0))
  end.
  { eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply; [eapply d_apply;
      [apply closed_in_context, (numeral_subset_induction _
        (fsucc H) (fsucc Q) (fsucc z) (fsucc O) v0)
      |mnth 5] |mnth 4] |] |] |].
    - apply d_all, d_impl.
      cbn [List.map]; unfold shift; rewrite predicate_subset_rename.
      eapply d_and_left, predicate_subset_member; [mnth 1 |mhead].
    - eapply predicate_subset_intro; [mhead |mnth 3 |mnth 2].
    - apply d_all, d_impl, d_all, d_impl, d_impl.
      cbn [List.map]; unfold shift; rewrite !predicate_subset_rename, !predicate_closed_rename.
      eapply predicate_subset_intro; [mnth 3 |mnth 1 |].
      eapply predicate_closed_apply with (x := v1); [mnth 4 | | |mnth 1 |mhead].
      + eapply d_and_left, predicate_subset_member; [mnth 3 |mnth 2].
      + eapply d_and_right, predicate_subset_member; [mnth 3 |mnth 2]. }
  eapply cut; [exact HB |].
  apply d_all, d_impl; cbn [List.map]; unfold shift; rewrite predicate_subset_rename.
  eapply d_and_right, predicate_subset_member; [mnth 2 |].
  eapply subset_member; [mnth 1 |mhead].
Qed.

Print Assumptions numeral_bounded_induction.

End MaterialNumeralDomain.
