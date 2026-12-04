(** Internal finite set bounds for ORIGINAL ordered pairs. The base need
    not be transitive; no hierarchy, cardinal assumption or Choice is used. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs.

Module MaterialCartesian.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs.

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

Lemma union_intro n G (U A a x : Fin n) :
  derives Z.BZC n G (Z.unionF U A) -> derives Z.BZC n G (member a A) ->
  derives Z.BZC n G (member x a) -> derives Z.BZC n G (member x U).
Proof.
  intros HU Ha Hx; eapply d_apply;
    [exact (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ x HU)) |].
  apply (d_exists _ _ _ _ a); cbn [instantiate rename]; apply d_and; assumption.
Qed.
Theorem union_exists n (A : Fin n) :
  derives Z.BZC n nil (ex (Z.unionF v0 (fsucc A))).
Proof.
  exact (d_specialize _ _ _ _ A (d_axiom Z.BZC n nil _
    (Z.bzc_zermelo n _ (Z.bz_union n)))).
Qed.
Theorem power_exists n (A : Fin n) :
  derives Z.BZC n nil (ex (Z.powerF v0 (fsucc A))).
Proof.
  exact (d_specialize _ _ _ _ A (d_axiom Z.BZC n nil _
    (Z.bzc_zermelo n _ (Z.bz_powerset n)))).
Qed.
Lemma power_intro n G (Q A x : Fin n) :
  derives Z.BZC n G (Z.powerF Q A) -> derives Z.BZC n G (Z.subsetF x A) ->
  derives Z.BZC n G (member x Q).
Proof.
  intros HQ Hx; eapply d_apply;
    [exact (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ x HQ)) |exact Hx].
Qed.

Theorem pair_subset n (P x y A : Fin n) :
  derives Z.BZC n nil (impl (Z.pairF P x y)
    (impl (member x A) (impl (member y A) (Z.subsetF P A)))).
Proof.
  apply d_impl, d_impl, d_impl, d_all, d_impl.
  assert (HC : derives Z.BZC (S n)
    (member v0 (fsucc P) :: map shift (member y A :: member x A :: Z.pairF P x y :: nil))
    (disj (equal v0 (fsucc x)) (equal v0 (fsucc y)))).
  { eapply pair_cases; mget. }
  eapply d_or_elim; [exact HC | |].
  - eapply member_element_transport; [apply equality_symmetric; mget |mget].
  - eapply member_element_transport; [apply equality_symmetric; mget |mget].
Qed.
Theorem singleton_subset n (s x A : Fin n) :
  derives Z.BZC n nil (impl (singletonF s x) (impl (member x A) (Z.subsetF s A))).
Proof.
  apply d_impl, d_impl, d_all, d_impl.
  eapply member_element_transport with (x := fsucc x).
  - apply equality_symmetric; eapply singleton_cases; mget.
  - mget.
Qed.
Theorem empty_subset n (E A : Fin n) :
  derives Z.BZC n nil (impl (Z.emptyF E) (Z.subsetF E A)).
Proof. apply d_impl, d_all, d_impl; eapply d_false, empty_elim; mget. Qed.

Lemma pair_in_power n G (Q A P x y : Fin n) :
  derives Z.BZC n G (Z.powerF Q A) -> derives Z.BZC n G (Z.pairF P x y) ->
  derives Z.BZC n G (member x A) -> derives Z.BZC n G (member y A) ->
  derives Z.BZC n G (member P Q).
Proof.
  intros HQ HP HX HY; eapply power_intro; [exact HQ |].
  eapply d_apply; [|exact HY]; eapply d_apply; [|exact HX];
    eapply d_apply; [apply closed_in_context, pair_subset |exact HP].
Qed.
Lemma singleton_in_power n G (Q A s x : Fin n) :
  derives Z.BZC n G (Z.powerF Q A) -> derives Z.BZC n G (singletonF s x) ->
  derives Z.BZC n G (member x A) -> derives Z.BZC n G (member s Q).
Proof.
  intros HQ HS HX; eapply power_intro; [exact HQ |].
  eapply d_apply; [|exact HX]; eapply d_apply;
    [apply closed_in_context, singleton_subset |exact HS].
Qed.
Lemma empty_in_power n G (Q A E : Fin n) :
  derives Z.BZC n G (Z.powerF Q A) -> derives Z.BZC n G (Z.emptyF E) ->
  derives Z.BZC n G (member E Q).
Proof.
  intros HQ HE; eapply power_intro; [exact HQ |].
  eapply d_apply; [apply closed_in_context, empty_subset |exact HE].
Qed.

Definition bound_dataF {n} (S Q R U D B : Fin n) :=
  conj (Z.powerF Q S) (conj (Z.powerF R Q)
    (conj (Z.pairF U Q R) (conj (Z.unionF D U) (Z.powerF B D)))).

Lemma components_bound n G (e s P E t x y S Q R U D B : Fin n) :
  derives Z.BZC n G (bound_dataF S Q R U D B) ->
  derives Z.BZC n G (componentsF e s P E t x y) ->
  derives Z.BZC n G (member x S) -> derives Z.BZC n G (member y S) ->
  derives Z.BZC n G (member e B).
Proof.
  intros HD HC HX HY.
  assert (HS : derives Z.BZC n G (member s Q)).
  { eapply singleton_in_power; [mproject HD |mproject HC |exact HX]. }
  assert (HT : derives Z.BZC n G (member t Q)).
  { eapply singleton_in_power; [mproject HD |mproject HC |exact HY]. }
  assert (HE : derives Z.BZC n G (member E Q)).
  { eapply empty_in_power; [mproject HD |mproject HC]. }
  assert (HP : derives Z.BZC n G (member P R)).
  { eapply pair_in_power; [mproject HD |mproject HC |exact HE |exact HT]. }
  assert (HSD : derives Z.BZC n G (member s D)).
  { eapply union_intro; [mproject HD |eapply pair_left; mproject HD |exact HS]. }
  assert (HPD : derives Z.BZC n G (member P D)).
  { eapply union_intro; [mproject HD |eapply pair_right; mproject HD |exact HP]. }
  eapply pair_in_power; [mproject HD |mproject HC |exact HSD |exact HPD].
Qed.

Theorem ordered_pair_bound n (e x y S Q R U D B : Fin n) :
  derives Z.BZC n nil (impl (bound_dataF S Q R U D B)
    (impl (member x S) (impl (member y S)
      (impl (Z.ordered_pairF e x y) (member e B))))).
Proof.
  apply d_impl, d_impl, d_impl, d_impl.
  assert (HO : derives Z.BZC n
    (Z.ordered_pairF e x y :: member y S :: member x S :: bound_dataF S Q R U D B :: nil)
    (Z.ordered_pairF e x y)) by mget.
  eapply d_exists_elim; [exact HO |].
  do 3 (eapply d_exists_elim; [mhead |]).
  eapply components_bound with (s := v3) (P := v2) (E := v1) (t := v0)
    (x := up4 x) (y := up4 y) (S := up4 S)
    (Q := up4 Q) (R := up4 R) (U := up4 U) (D := up4 D).
  - mget.
  - mcomponents_at 0.
  - mget.
  - mget.
Qed.

Definition pair_boundF {n} (B X Y : Fin n) :=
  all (impl (member v0 (fsucc X))
    (all (impl (member v0 (fsucc (fsucc Y)))
      (all (impl (Z.ordered_pairF v0 v2 v1)
        (member v0 (fsucc (fsucc (fsucc B))))))))).

Lemma pair_bound_apply n G (B X Y e x y : Fin n) :
  derives Z.BZC n G (pair_boundF B X Y) ->
  derives Z.BZC n G (member x X) -> derives Z.BZC n G (member y Y) ->
  derives Z.BZC n G (Z.ordered_pairF e x y) -> derives Z.BZC n G (member e B).
Proof.
  intros HB HX HY HO.
  pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ x HB) HX) as H1.
  pose proof (d_apply _ _ _ _ _ (d_specialize _ _ _ _ y H1) HY) as H2.
  exact (d_apply _ _ _ _ _ (d_specialize _ _ _ _ e H2) HO).
Qed.

(** For an arbitrary base A, use Q=P(A), R=P(Q), U={Q,R}, D=union U,
    B=P(D). Mixing Q and R avoids any unproved transitivity/cumulativity
    assumption about A. This is a fixed finite construction, not Replacement. *)
Theorem pair_bound_exists n (A : Fin n) :
  derives Z.BZC n nil (ex (pair_boundF v0 (fsucc A) (fsucc A))).
Proof.
  eapply d_exists_elim; [apply power_exists |].
  eapply d_exists_elim; [apply closed_in_context, (power_exists _ v0) |].
  eapply d_exists_elim; [apply closed_in_context, (pair_exists _ v1 v0) |].
  eapply d_exists_elim; [apply closed_in_context, (union_exists _ v0) |].
  eapply d_exists_elim; [apply closed_in_context, (power_exists _ v0) |].
  apply (d_exists _ _ _ _ v0); cbn [instantiate shift rename].
  apply d_all, d_impl, d_all, d_impl, d_all, d_impl.
  eapply d_apply.
  - eapply d_apply.
    + eapply d_apply.
      * eapply d_apply.
        -- apply closed_in_context, (ordered_pair_bound _ v0 v2 v1 (up8 A) v7 v6 v5 v4 v3).
        -- repeat apply d_and; mget.
      * mget.
    + mget.
  - mget.
Qed.

Theorem cartesian_bound_exists n (X Y : Fin n) :
  derives Z.BZC n nil (ex (pair_boundF v0 (fsucc X) (fsucc Y))).
Proof.
  eapply d_exists_elim; [apply (pair_exists n X Y) |].
  eapply d_exists_elim; [apply closed_in_context, (union_exists _ v0) |].
  eapply d_exists_elim; [apply closed_in_context, (pair_bound_exists _ v0) |].
  apply (d_exists _ _ _ _ v0); cbn [instantiate shift rename].
  apply d_all, d_impl, d_all, d_impl, d_all, d_impl.
  eapply pair_bound_apply with (X := v4) (Y := v4) (x := v2) (y := v1).
  - mget.
  - eapply union_intro; [mget |eapply pair_left; mget |mget].
  - eapply union_intro; [mget |eapply pair_right; mget |mget].
  - mget.
Qed.

Definition edgeF {n} (X Y e : Fin n) :=
  ex (conj (member v0 (fsucc X))
    (ex (conj (member v0 (fsucc (fsucc Y)))
      (Z.ordered_pairF (fsucc (fsucc e)) v1 v0)))).
Definition cartesian_predicate {n} (X Y : Fin n) : Bounded.Formula (S n) :=
  Bounded.ex (fsucc X) (Bounded.ex (fsucc (fsucc Y)) (Bounded.coupleF v2 v1 v0)).
Definition cartesianF {n} (C X Y : Fin n) :=
  all (iffF (member v0 (fsucc C)) (edgeF (fsucc X) (fsucc Y) v0)).
Definition separated_cartesianF {n} (C B X Y : Fin n) :=
  all (iffF (member v0 (fsucc C))
    (conj (member v0 (fsucc B)) (edgeF (fsucc X) (fsucc Y) v0))).

Theorem edge_in_bound n (B X Y e : Fin n) :
  derives Z.BZC n nil (impl (pair_boundF B X Y) (impl (edgeF X Y e) (member e B))).
Proof.
  apply d_impl, d_impl.
  assert (HE : derives Z.BZC n (edgeF X Y e :: pair_boundF B X Y :: nil) (edgeF X Y e)) by mget.
  eapply d_exists_elim; [exact HE |].
  eapply d_exists_elim; [mhead |].
  eapply pair_bound_apply with (X := fsucc (fsucc X)) (Y := fsucc (fsucc Y))
    (x := v1) (y := v0); mget.
Qed.

Theorem separated_cartesian_exists n (B X Y : Fin n) :
  derives Z.BZC n nil (ex (separated_cartesianF v0 (fsucc B) (fsucc X) (fsucc Y))).
Proof.
  change (derives Z.BZC n nil (bounded_separation B (cartesian_predicate X Y))).
  apply d_axiom, Z.bzc_zermelo, Z.bz_separation.
Qed.

Theorem separated_cartesian_correct n (C B X Y : Fin n) :
  derives Z.BZC n nil (impl (pair_boundF B X Y)
    (impl (separated_cartesianF C B X Y) (cartesianF C X Y))).
Proof.
  apply d_impl, d_impl, d_all, d_and; apply d_impl.
  - eapply d_and_right; eapply d_apply; [|mget].
    lazymatch goal with |- derives ?T ?k ?G _ =>
      assert (HS : derives T k G (separated_cartesianF (fsucc C) (fsucc B) (fsucc X) (fsucc Y))) by mget
    end.
    exact (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ v0 HS)).
  - eapply d_apply.
    + lazymatch goal with |- derives ?T ?k ?G _ =>
        assert (HS : derives T k G (separated_cartesianF (fsucc C) (fsucc B) (fsucc X) (fsucc Y))) by mget
      end.
      exact (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ v0 HS)).
    + apply d_and; [|mget].
      eapply d_apply; [|mget]; eapply d_apply; [apply closed_in_context, edge_in_bound |mget].
Qed.

Theorem cartesian_exists n (X Y : Fin n) :
  derives Z.BZC n nil (ex (cartesianF v0 (fsucc X) (fsucc Y))).
Proof.
  eapply d_exists_elim; [apply cartesian_bound_exists |].
  eapply d_exists_elim.
  - apply closed_in_context, (separated_cartesian_exists _ v0 (fsucc X) (fsucc Y)).
  - apply (d_exists _ _ _ _ v0); cbn [instantiate shift rename].
    eapply d_apply; [|mget]; eapply d_apply;
      [apply closed_in_context, separated_cartesian_correct |mget].
Qed.

Lemma cartesian_member n G (C X Y e : Fin n) :
  derives Z.BZC n G (cartesianF C X Y) -> derives Z.BZC n G (member e C) ->
  derives Z.BZC n G (edgeF X Y e).
Proof.
  intros HC HE; eapply d_apply;
    [exact (d_and_left _ _ _ _ _ (d_specialize _ _ _ _ e HC)) |exact HE].
Qed.
Lemma cartesian_intro n G (C X Y e x y : Fin n) :
  derives Z.BZC n G (cartesianF C X Y) -> derives Z.BZC n G (Z.ordered_pairF e x y) ->
  derives Z.BZC n G (member x X) -> derives Z.BZC n G (member y Y) ->
  derives Z.BZC n G (member e C).
Proof.
  intros HC HO HX HY; eapply d_apply;
    [exact (d_and_right _ _ _ _ _ (d_specialize _ _ _ _ e HC)) |].
  apply (d_exists _ _ _ _ x); cbn [instantiate rename]; apply d_and; [exact HX |].
  apply (d_exists _ _ _ _ y); cbn [instantiate rename]; apply d_and; assumption.
Qed.

Theorem cartesian_application n (C X Y x y : Fin n) :
  derives Z.BZC n nil (impl (cartesianF C X Y)
    (iffF (Z.applicationF C x y) (conj (member x X) (member y Y)))).
Proof.
  apply d_impl, d_and; apply d_impl.
  - assert (HA : derives Z.BZC n
      (Z.applicationF C x y :: cartesianF C X Y :: nil) (Z.applicationF C x y)) by mget.
    eapply d_exists_elim; [exact HA |].
    lazymatch goal with |- derives ?T ?k ?G _ =>
      assert (HE : derives T k G (edgeF (fsucc X) (fsucc Y) v0)) by
        (eapply cartesian_member; mget)
    end.
    eapply d_exists_elim; [exact HE |].
    eapply d_exists_elim; [mhead |].
    lazymatch goal with |- derives ?T ?k ?G _ =>
      assert (EQ : derives T k G
        (conj (equal (fsucc (fsucc (fsucc x))) v1) (equal (fsucc (fsucc (fsucc y))) v0))) by
        (eapply d_apply;
          [eapply d_apply;
            [eapply d_apply;
              [apply closed_in_context, (ordered_pair_injective _ v2 v2
                (fsucc (fsucc (fsucc x))) v1 (fsucc (fsucc (fsucc y))) v0) |mget] |mget]
            |apply d_reflexivity])
    end.
    apply d_and.
    + eapply member_element_transport with (x := v1);
        [apply equality_symmetric; exact (d_and_left _ _ _ _ _ EQ) |mget].
    + eapply member_element_transport with (x := v0);
        [apply equality_symmetric; exact (d_and_right _ _ _ _ _ EQ) |mget].
  - eapply d_exists_elim; [apply closed_in_context, (ordered_pair_exists n x y) |].
    apply (d_exists _ _ _ _ v0); cbn [instantiate shift rename]; apply d_and; [|mget].
    eapply cartesian_intro with (x := fsucc x) (y := fsucc y); mget.
Qed.

Print Assumptions union_exists.
Print Assumptions power_exists.
Print Assumptions pair_subset.
Print Assumptions singleton_subset.
Print Assumptions empty_subset.
Print Assumptions ordered_pair_bound.
Print Assumptions pair_bound_apply.
Print Assumptions pair_bound_exists.
Print Assumptions cartesian_bound_exists.
Print Assumptions edge_in_bound.
Print Assumptions separated_cartesian_exists.
Print Assumptions separated_cartesian_correct.
Print Assumptions cartesian_exists.
Print Assumptions cartesian_application.
End MaterialCartesian.
