(** Internal BZC proofs for the original non-Kuratowski ordered pair.
    No Ens satisfaction or semantic completeness theorem is used. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas.
From PTSrkBZCModel Require Import MaterialLogic.

Module MaterialPairs.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Import M MaterialLogic.MaterialLogic.

Local Abbreviation v0 := fzero.
Local Abbreviation v1 := (fsucc v0).
Local Abbreviation v2 := (fsucc v1).
Local Abbreviation v3 := (fsucc v2).
Local Abbreviation v4 := (fsucc v3).
Local Abbreviation v5 := (fsucc v4).
Local Abbreviation v6 := (fsucc v5).
Local Abbreviation v7 := (fsucc v6).
Local Definition up4 {n} (i : Fin n) := fsucc (fsucc (fsucc (fsucc i))).
Local Definition up5 {n} (i : Fin n) := fsucc (up4 i).
Local Definition up8 {n} (i : Fin n) := up4 (up4 i).

Definition singletonF {n} (s x : Fin n) := embed_bounded (Bounded.singletonF s x).

Ltac mproject H := first [exact H |
  lazymatch type of H with
  | derives ?T ?n ?G ?r =>
    let r' := eval hnf in r in lazymatch r' with
    | conj ?p ?q =>
    first [let L := constr:(d_and_left T n G p q H) in mproject L |
      let R := constr:(d_and_right T n G p q H) in mproject R]
    end
  end].
Ltac mget :=
  cbn [List.map];
  lazymatch goal with |- derives ?T ?n ?G _ =>
    let rec search D skip :=
      lazymatch D with
      | cons ?p ?tail => first [
        let H := constr:(d_hyp T n G p ltac:(skip; left; reflexivity)) in
          mproject H | let next := ltac:(skip; right) in search tail next]
      end in
    search G ltac:(idtac)
  end.

Lemma member_transport n G (x A B : Fin n) :
  derives Z.BZC n G (equal A B) -> derives Z.BZC n G (member x A) ->
  derives Z.BZC n G (member x B).
Proof.
  intros E H; exact (d_equality _ _ _ (member (fsucc x) v0) A B E H).
Qed.
Lemma empty_elim n G (E x : Fin n) :
  derives Z.BZC n G (Z.emptyF E) -> derives Z.BZC n G (member x E) ->
  derives Z.BZC n G falsum.
Proof. intros HE Hx; eapply d_apply; [exact (d_specialize _ _ _ _ x HE) |exact Hx]. Qed.
Lemma pair_cases n G (P x y z : Fin n) :
  derives Z.BZC n G (Z.pairF P x y) -> derives Z.BZC n G (member z P) ->
  derives Z.BZC n G (disj (equal z x) (equal z y)).
Proof.
  intros HP Hz; eapply d_apply;
    [exact (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ z HP)) |exact Hz].
Qed.
Lemma pair_intro n G (P x y z : Fin n) :
  derives Z.BZC n G (Z.pairF P x y) ->
  derives Z.BZC n G (disj (equal z x) (equal z y)) -> derives Z.BZC n G (member z P).
Proof.
  intros HP Hz; eapply d_apply;
    [exact (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ z HP)) |exact Hz].
Qed.
Lemma pair_left n G (P x y : Fin n) :
  derives Z.BZC n G (Z.pairF P x y) -> derives Z.BZC n G (member x P).
Proof. intro HP; eapply pair_intro; [exact HP |apply d_or_left, d_reflexivity]. Qed.
Lemma pair_right n G (P x y : Fin n) :
  derives Z.BZC n G (Z.pairF P x y) -> derives Z.BZC n G (member y P).
Proof. intro HP; eapply pair_intro; [exact HP |apply d_or_right, d_reflexivity]. Qed.
Lemma singleton_member n G (s x : Fin n) :
  derives Z.BZC n G (singletonF s x) -> derives Z.BZC n G (member x s).
Proof. intro H; exact (d_and_left _ _ _ _ _ H). Qed.
Lemma singleton_cases n G (s x z : Fin n) :
  derives Z.BZC n G (singletonF s x) -> derives Z.BZC n G (member z s) ->
  derives Z.BZC n G (equal z x).
Proof.
  intros HS Hz; eapply d_apply;
    [exact (d_specialize _ _ _ _ z (d_and_right _ _ _ _ _ HS)) |exact Hz].
Qed.

Theorem pair_exists n (x y : Fin n) :
  derives Z.BZC n nil (ex (Z.pairF v0 (fsucc x) (fsucc y))).
Proof.
  exact (d_specialize _ _ _ _ y (d_specialize _ _ _ _ x
    (d_axiom Z.BZC n nil _ (Z.bzc_zermelo n _ (Z.bz_pairing n))))).
Qed.
Lemma pair_singleton n (s x : Fin n) :
  derives Z.BZC n nil (impl (Z.pairF s x x) (singletonF s x)).
Proof.
  apply d_impl, d_and.
  - eapply pair_left; mget.
  - apply d_all, d_impl.
    assert (HC : derives Z.BZC (S n)
      (member v0 (fsucc s) :: map shift (Z.pairF s x x :: nil))
      (disj (equal v0 (fsucc x)) (equal v0 (fsucc x)))).
    { eapply pair_cases; mget. }
    eapply d_or_elim; [exact HC |mget |mget].
Qed.
Theorem singleton_exists n (x : Fin n) :
  derives Z.BZC n nil (ex (singletonF v0 (fsucc x))).
Proof.
  eapply d_exists_elim; [apply pair_exists |].
  apply exists_shift_intro; eapply d_apply;
    [apply closed_in_context, pair_singleton |mget].
Qed.

Lemma singleton_injective n G (s t x y : Fin n) :
  derives Z.BZC n G (singletonF s x) -> derives Z.BZC n G (singletonF t y) ->
  derives Z.BZC n G (equal s t) -> derives Z.BZC n G (equal x y).
Proof.
  intros HS HT E; eapply singleton_cases; [exact HT |].
  eapply member_transport; [exact E |eapply singleton_member; exact HS].
Qed.

Lemma singleton_transport n G (s t x : Fin n) :
  derives Z.BZC n G (equal s t) -> derives Z.BZC n G (singletonF s x) ->
  derives Z.BZC n G (singletonF t x).
Proof.
  intros E H; exact (d_equality _ _ _ (singletonF v0 (fsucc x)) s t E H).
Qed.

Lemma pair_not_singleton n G (P E t x y : Fin n) :
  derives Z.BZC n G (Z.pairF P E t) -> derives Z.BZC n G (Z.emptyF E) ->
  derives Z.BZC n G (singletonF t y) -> derives Z.BZC n G (singletonF P x) ->
  derives Z.BZC n G falsum.
Proof.
  intros HP HE HT HS.
  assert (EX : derives Z.BZC n G (equal E x)).
  { eapply singleton_cases; [exact HS |eapply pair_left; exact HP]. }
  assert (TX : derives Z.BZC n G (equal t x)).
  { eapply singleton_cases; [exact HS |eapply pair_right; exact HP]. }
  eapply empty_elim; [exact HE |].
  eapply member_transport; [eapply equality_transitive; [exact TX |apply equality_symmetric; exact EX] |].
  eapply singleton_member; exact HT.
Qed.

Definition componentsF {n} (e s P E t x y : Fin n) :=
  conj (singletonF s x) (conj (Z.pairF e s P)
    (conj (Z.emptyF E) (conj (singletonF t y) (Z.pairF P E t)))).

Theorem components_injective n (e e' s s' P P' E E' t t' x x' y y' : Fin n) :
  derives Z.BZC n nil (impl (componentsF e s P E t x y)
    (impl (componentsF e' s' P' E' t' x' y')
      (impl (equal e e') (conj (equal x x') (equal y y'))))).
Proof.
  apply d_impl, d_impl, d_impl, d_and.
  - assert (HC : derives Z.BZC n
      (equal e e' :: componentsF e' s' P' E' t' x' y' :: componentsF e s P E t x y :: nil)
      (disj (equal s s') (equal s P'))).
    { eapply pair_cases; [mget |].
      eapply member_transport; [mget |eapply pair_left; mget]. }
    eapply d_or_elim; [exact HC | |].
    + eapply singleton_injective with (s := s) (t := s'); mget.
    + eapply d_false, pair_not_singleton with (P := P') (E := E') (t := t') (y := y') (x := x).
      * mget.
      * mget.
      * mget.
      * eapply singleton_transport with (s := s); mget.
  - assert (HC : derives Z.BZC n
      (equal e e' :: componentsF e' s' P' E' t' x' y' :: componentsF e s P E t x y :: nil)
      (disj (equal P s') (equal P P'))).
    { eapply pair_cases; [mget |].
      eapply member_transport; [mget |eapply pair_right; mget]. }
    eapply d_or_elim; [exact HC | |].
    + eapply d_false, pair_not_singleton with (P := P) (E := E) (t := t) (y := y) (x := x').
      * mget.
      * mget.
      * mget.
      * eapply singleton_transport with (s := s'); [apply equality_symmetric; mget |mget].
    + assert (HT : derives Z.BZC n
        (equal P P' :: equal e e' :: componentsF e' s' P' E' t' x' y' :: componentsF e s P E t x y :: nil)
        (disj (equal t E') (equal t t'))).
      { eapply pair_cases; [mget |].
        eapply member_transport; [mget |eapply pair_right; mget]. }
      eapply d_or_elim; [exact HT | |].
      * eapply d_false, empty_elim with (E := E') (x := y); [mget |].
        eapply member_transport; [mget |eapply singleton_member; mget].
      * eapply singleton_injective with (s := t) (t := t'); mget.
Qed.

Lemma member_element_transport n G (x y A : Fin n) :
  derives Z.BZC n G (equal x y) -> derives Z.BZC n G (member x A) ->
  derives Z.BZC n G (member y A).
Proof. intros E H; exact (d_equality _ _ _ (member v0 (fsucc A)) x y E H). Qed.

Lemma bounded_pair_cases n G (P x y z : Fin n) :
  derives Z.BZC n G (embed_bounded (Bounded.pairF P x y)) ->
  derives Z.BZC n G (member z P) -> derives Z.BZC n G (disj (equal z x) (equal z y)).
Proof.
  intros HP Hz; eapply d_apply;
    [exact (d_specialize _ _ _ _ z (d_and_right _ _ _ _ _ (d_and_right _ _ _ _ _ HP))) |exact Hz].
Qed.

Theorem bounded_pair_equivalent n (P x y : Fin n) :
  derives Z.BZC n nil (iffF (Z.pairF P x y) (embed_bounded (Bounded.pairF P x y))).
Proof.
  apply d_and; apply d_impl.
  - apply d_and; [eapply pair_left; mget |apply d_and; [eapply pair_right; mget |]].
    apply d_all, d_impl; eapply pair_cases; mget.
  - apply d_all, d_and; apply d_impl.
    + eapply bounded_pair_cases; mget.
    + assert (HC : derives Z.BZC (S n)
        (disj (equal v0 (fsucc x)) (equal v0 (fsucc y)) ::
          map shift (embed_bounded (Bounded.pairF P x y) :: nil))
        (disj (equal v0 (fsucc x)) (equal v0 (fsucc y)))) by mget.
      eapply d_or_elim; [exact HC | |].
      * eapply member_element_transport; [apply equality_symmetric; mget |mget].
      * eapply member_element_transport; [apply equality_symmetric; mget |mget].
Qed.

Theorem ordered_pair_intro n (e s P E t x y : Fin n) :
  derives Z.BZC n nil (impl (componentsF e s P E t x y) (Z.ordered_pairF e x y)).
Proof.
  apply d_impl; unfold Z.ordered_pairF, Bounded.coupleF; cbn [embed_bounded].
  apply (d_exists _ _ _ _ s); cbn [instantiate rename].
  apply d_and; [eapply pair_left; mget |apply d_and; [mget |]].
  apply (d_exists _ _ _ _ P); cbn [instantiate rename].
  apply d_and; [eapply pair_right; mget |apply d_and; [|]].
  - eapply d_apply; [eapply d_and_left; apply closed_in_context, bounded_pair_equivalent |mget].
  - apply (d_exists _ _ _ _ E); cbn [instantiate rename].
    apply d_and; [eapply pair_left; mget |apply d_and; [mget |]].
    apply (d_exists _ _ _ _ t); cbn [instantiate rename].
    apply d_and; [eapply pair_right; mget |apply d_and; [mget |]].
    eapply d_apply; [eapply d_and_left; apply closed_in_context, bounded_pair_equivalent |mget].
Qed.

Ltac mpair := first [mget |
  eapply d_apply; [eapply d_and_right; apply closed_in_context, bounded_pair_equivalent |mget]].
Ltac mcomponents := apply d_and; [mget |apply d_and; [mpair |
  apply d_and; [mget |apply d_and; [mget |mpair]]]].
Ltac mhead :=
  cbn [List.map];
  lazymatch goal with |- derives ?T ?n ?G _ =>
    lazymatch G with cons ?p _ =>
      let H := constr:(d_hyp T n G p (or_introl eq_refl)) in
      mproject H
    end
  end.

(** Witness blocks have fixed positions. Use those receipts rather than
    comparing every deeply shifted formula with every component. *)
Ltac mnth index :=
  cbn [List.map];
  lazymatch goal with |- derives ?T ?n ?G _ =>
    let rec pick D k skip := lazymatch k with
    | O => lazymatch D with cons ?p _ =>
        let H := constr:(d_hyp T n G p ltac:(skip; left; reflexivity)) in mproject H
      end
    | S ?j => lazymatch D with cons _ ?tail =>
        let next := ltac:(skip; right) in pick tail j next
      end
    end in pick G index ltac:(idtac)
  end.
Ltac mcomponents_at offset :=
  let ks := eval compute in (offset + 3) in
  let kp := eval compute in (offset + 2) in
  let ke := eval compute in (offset + 1) in
  apply d_and; [mnth ks |apply d_and; [
    eapply d_apply; [eapply d_and_right; apply closed_in_context, bounded_pair_equivalent |mnth kp] |
    apply d_and; [mnth ke |apply d_and; [mnth offset |
      eapply d_apply; [eapply d_and_right; apply closed_in_context, bounded_pair_equivalent |mnth offset]]]]].

Theorem ordered_pair_injective n (e e' x x' y y' : Fin n) :
  derives Z.BZC n nil (impl (Z.ordered_pairF e x y)
    (impl (Z.ordered_pairF e' x' y')
      (impl (equal e e') (conj (equal x x') (equal y y'))))).
Proof.
  apply d_impl, d_impl, d_impl.
  assert (HO : derives Z.BZC n
    (equal e e' :: Z.ordered_pairF e' x' y' :: Z.ordered_pairF e x y :: nil)
    (Z.ordered_pairF e x y)) by mget.
  eapply d_exists_elim; [exact HO |].
  do 3 (eapply d_exists_elim; [mhead |]).
  lazymatch goal with |- derives ?T ?k ?G _ =>
    assert (HO' : derives T k G (Z.ordered_pairF (up4 e') (up4 x') (up4 y'))) by mget
  end.
  eapply d_exists_elim; [exact HO' |].
  do 3 (eapply d_exists_elim; [mhead |]).
  eapply d_apply.
  - eapply d_apply.
    + eapply d_apply.
      * apply closed_in_context, (components_injective _ (up8 e) (up8 e')
          v7 v3 v6 v2 v5 v1 v4 v0 (up8 x) (up8 x') (up8 y) (up8 y')).
      * mcomponents_at 4.
    + mcomponents_at 0.
  - mget.
Qed.

Theorem empty_exists n : derives Z.BZC n nil (ex (Z.emptyF v0)).
Proof. apply d_axiom, Z.bzc_zermelo, Z.bz_empty. Qed.

Theorem ordered_pair_exists n (x y : Fin n) :
  derives Z.BZC n nil (ex (Z.ordered_pairF v0 (fsucc x) (fsucc y))).
Proof.
  eapply d_exists_elim; [apply (singleton_exists n x) |].
  eapply d_exists_elim; [apply closed_in_context, empty_exists |].
  eapply d_exists_elim; [apply closed_in_context, (singleton_exists _ (fsucc (fsucc y))) |].
  eapply d_exists_elim; [apply closed_in_context, (pair_exists _ v1 v0) |].
  eapply d_exists_elim; [apply closed_in_context, (pair_exists _ v3 v0) |].
  apply (d_exists _ _ _ _ v0); cbn [instantiate shift rename].
  eapply d_apply.
  - apply closed_in_context, (ordered_pair_intro _ v0 v4 v1 v3 v2 (up5 x) (up5 y)).
  - mcomponents.
Qed.

Lemma set_extensionality n G (A B : Fin n) :
  derives Z.BZC n G (all (iffF (member v0 (fsucc A)) (member v0 (fsucc B)))) ->
  derives Z.BZC n G (equal A B).
Proof.
  intro H; eapply d_apply; [|exact H].
  exact (d_specialize _ _ _ _ B (d_specialize _ _ _ _ A
    (d_axiom Z.BZC n G _ (Z.bzc_zermelo n _ (Z.bz_extensionality n))))).
Qed.

Theorem singleton_unique n (s t x : Fin n) :
  derives Z.BZC n nil (impl (singletonF s x) (impl (singletonF t x) (equal s t))).
Proof.
  apply d_impl, d_impl; apply set_extensionality, d_all, d_and; apply d_impl.
  - eapply member_element_transport with (x := fsucc x).
    + apply equality_symmetric; eapply singleton_cases with (s := fsucc s); mget.
    + eapply singleton_member; mget.
  - eapply member_element_transport with (x := fsucc x).
    + apply equality_symmetric; eapply singleton_cases with (s := fsucc t); mget.
    + eapply singleton_member; mget.
Qed.
Theorem empty_unique n (E F : Fin n) :
  derives Z.BZC n nil (impl (Z.emptyF E) (impl (Z.emptyF F) (equal E F))).
Proof.
  apply d_impl, d_impl; apply set_extensionality, d_all, d_and; apply d_impl.
  - eapply d_false, empty_elim with (E := fsucc E); mget.
  - eapply d_false, empty_elim with (E := fsucc F); mget.
Qed.
Theorem pair_unique n (P Q x y : Fin n) :
  derives Z.BZC n nil (impl (Z.pairF P x y) (impl (Z.pairF Q x y) (equal P Q))).
Proof.
  apply d_impl, d_impl; apply set_extensionality, d_all, d_and; apply d_impl.
  - eapply pair_intro; [mget |eapply pair_cases with (P := fsucc P); mget].
  - eapply pair_intro; [mget |eapply pair_cases with (P := fsucc Q); mget].
Qed.

Lemma pair_congruence n G (P Q x x' y y' : Fin n) :
  derives Z.BZC n G (Z.pairF P x y) -> derives Z.BZC n G (Z.pairF Q x' y') ->
  derives Z.BZC n G (equal x x') -> derives Z.BZC n G (equal y y') ->
  derives Z.BZC n G (equal P Q).
Proof.
  intros HP HQ EX EY.
  assert (HQ' : derives Z.BZC n G (Z.pairF Q x y')).
  { exact (d_equality _ _ _ (Z.pairF (fsucc Q) v0 (fsucc y')) x' x
      (equality_symmetric _ _ _ _ _ EX) HQ). }
  assert (HQ'' : derives Z.BZC n G (Z.pairF Q x y)).
  { exact (d_equality _ _ _ (Z.pairF (fsucc Q) (fsucc x) v0) y' y
      (equality_symmetric _ _ _ _ _ EY) HQ'). }
  eapply d_apply; [|exact HQ'']; eapply d_apply; [|exact HP].
  apply closed_in_context, pair_unique.
Qed.

Theorem components_unique n (e e' s s' P P' E E' t t' x y : Fin n) :
  derives Z.BZC n nil (impl (componentsF e s P E t x y)
    (impl (componentsF e' s' P' E' t' x y) (equal e e'))).
Proof.
  apply d_impl, d_impl.
  assert (HS : derives Z.BZC n
    (componentsF e' s' P' E' t' x y :: componentsF e s P E t x y :: nil) (equal s s')).
  { eapply d_apply; [eapply d_apply; [apply closed_in_context, singleton_unique |mget] |mget]. }
  assert (HE : derives Z.BZC n
    (componentsF e' s' P' E' t' x y :: componentsF e s P E t x y :: nil) (equal E E')).
  { eapply d_apply; [eapply d_apply; [apply closed_in_context, empty_unique |mget] |mget]. }
  assert (HT : derives Z.BZC n
    (componentsF e' s' P' E' t' x y :: componentsF e s P E t x y :: nil) (equal t t')).
  { eapply d_apply; [eapply d_apply; [apply closed_in_context, singleton_unique |mget] |mget]. }
  assert (HP : derives Z.BZC n
    (componentsF e' s' P' E' t' x y :: componentsF e s P E t x y :: nil) (equal P P')).
  { eapply pair_congruence; [mget |mget |exact HE |exact HT]. }
  eapply pair_congruence; [mget |mget |exact HS |exact HP].
Qed.

Theorem ordered_pair_unique n (e e' x y : Fin n) :
  derives Z.BZC n nil (impl (Z.ordered_pairF e x y)
    (impl (Z.ordered_pairF e' x y) (equal e e'))).
Proof.
  apply d_impl, d_impl.
  assert (HO : derives Z.BZC n
    (Z.ordered_pairF e' x y :: Z.ordered_pairF e x y :: nil)
    (Z.ordered_pairF e x y)) by mget.
  eapply d_exists_elim; [exact HO |].
  do 3 (eapply d_exists_elim; [mhead |]).
  lazymatch goal with |- derives ?T ?k ?G _ =>
    assert (HO' : derives T k G (Z.ordered_pairF (up4 e') (up4 x) (up4 y))) by mget
  end.
  eapply d_exists_elim; [exact HO' |].
  do 3 (eapply d_exists_elim; [mhead |]).
  eapply d_apply.
  - eapply d_apply.
    + apply closed_in_context, (components_unique _ (up8 e) (up8 e')
        v7 v3 v6 v2 v5 v1 v4 v0 (up8 x) (up8 y)).
    + mcomponents_at 4.
  - mcomponents_at 0.
Qed.

Theorem ordered_pair_application n (e g x y : Fin n) :
  derives Z.BZC n nil (impl (Z.ordered_pairF e x y)
    (iffF (Z.applicationF g x y) (member e g))).
Proof.
  apply d_impl, d_and; apply d_impl.
  - assert (HA : derives Z.BZC n
      (Z.applicationF g x y :: Z.ordered_pairF e x y :: nil) (Z.applicationF g x y)) by mget.
    eapply d_exists_elim; [exact HA |].
    eapply member_element_transport with (x := v0); [|mget].
    apply equality_symmetric; eapply d_apply.
    + eapply d_apply; [apply closed_in_context, ordered_pair_unique |mget].
    + mget.
  - apply (d_exists _ _ _ _ e); cbn [instantiate rename]; apply d_and; mget.
Qed.

Print Assumptions pair_exists.
Print Assumptions singleton_exists.
Print Assumptions singleton_injective.
Print Assumptions components_injective.
Print Assumptions bounded_pair_equivalent.
Print Assumptions ordered_pair_intro.
Print Assumptions ordered_pair_injective.
Print Assumptions ordered_pair_exists.
Print Assumptions singleton_unique.
Print Assumptions empty_unique.
Print Assumptions pair_unique.
Print Assumptions components_unique.
Print Assumptions ordered_pair_unique.
Print Assumptions ordered_pair_application.
End MaterialPairs.
