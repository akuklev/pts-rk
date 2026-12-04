(** Bounded subset-invariant induction in the ORIGINAL material calculus.
    The premise is closure of the bounded property subset, NOT the desired
    conclusion on the least relation. Its closure must itself be derived. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrkModel Require Import MaterialSetTheory MaterialZermelo BoundedFormulas
  BoundedFormulaTransport.
From PTSrkBZCModel Require Import MaterialLogic MaterialPairs MaterialClosure
  MaterialBoundedSelection.

Module MaterialClosureInduction.
Module M := MaterialSetTheory.MaterialSetTheory.
Module Z := MaterialZermelo.MaterialZermelo.
Module MC := MaterialClosure.MaterialClosure.
Module MS := MaterialBoundedSelection.MaterialBoundedSelection.
Import M MaterialLogic.MaterialLogic MaterialPairs.MaterialPairs MC.
Local Abbreviation v0 := fzero.

Lemma fiber_rename {n m} q (J C : Fin n) (h : Fin n -> Fin m) :
  rename h (MS.fiberF q J C) =
  MS.fiberF (rename_formula (weak h) q) (h J) (h C).
Proof. unfold MS.fiberF; cbn [rename iffF]; rewrite embed_rename; reflexivity. Qed.

(** For the fixed bounded predicate q, its subset of J is closed under the
    EXISTING positive operator. This condition refers to no least relation.
    Quantifying over its exact set witnesses avoids arbitrary Prop atoms or
    an unbounded-Separation hypothesis. *)
Definition invariantF {k n} p (f : Fin k -> Fin n) (J : Fin n)
    (q : Bounded.Formula (S n)) :=
  all (impl (MS.fiberF (rename_formula (weak (@fsucc n)) q) (fsucc J) v0)
    (closedF p (fun i => fsucc (f i)) (fsucc J) v0)).

Lemma invariant_rename {k n m} p (f : Fin k -> Fin n) J q (h : Fin n -> Fin m) :
  rename h (invariantF p f J q) =
  invariantF p (fun i => h (f i)) (h J) (rename_formula (weak h) q).
Proof.
  unfold invariantF; cbn [rename]; rewrite fiber_rename, closed_rename.
  rewrite !bounded_rename_comp.
  assert (E : rename_formula (fun i => weak (weak h) (weak fsucc i)) q =
    rename_formula (fun i => weak fsucc (weak h i)) q).
  { apply bounded_rename_ext; intro i; dependent elimination i; reflexivity. }
  rewrite E; reflexivity.
Qed.
Lemma invariant_apply k n C p (f : Fin k -> Fin n) J q R :
  derives Z.BZC n C (invariantF p f J q) ->
  derives Z.BZC n C (MS.fiberF q J R) -> derives Z.BZC n C (closedF p f J R).
Proof.
  intros HI HR; pose proof (d_specialize _ _ _ _ R HI) as HS.
  unfold instantiate in HS; cbn [rename] in HS; rewrite fiber_rename, closed_rename in HS.
  rewrite bounded_rename_comp in HS.
  assert (E : rename_formula (fun i : Fin (S n) =>
      weak (fin_match R (fun i => i)) (weak fsucc i)) q = q).
  { transitivity (rename_formula (fun i => i) q);
      [apply bounded_rename_ext; intro i; dependent elimination i; reflexivity |apply bounded_rename_id]. }
  rewrite E in HS; exact (d_apply _ _ _ _ _ HS HR).
Qed.

Definition propertyF {n} (q : Bounded.Formula (S n)) (D : Fin n) :=
  all (impl (member v0 (fsucc D)) (embed_bounded q)).
Lemma property_rename {n m} q (D : Fin n) (h : Fin n -> Fin m) :
  rename h (propertyF q D) = propertyF (rename_formula (weak h) q) (h D).
Proof. unfold propertyF; cbn [rename]; rewrite embed_rename; reflexivity. Qed.
Theorem property_from_subset n q (J D C : Fin n) :
  derives Z.BZC n nil (impl (MS.fiberF q J C)
    (impl (Z.subsetF D C) (propertyF q D))).
Proof.
  apply d_impl, d_impl, d_all, d_impl; rewrite <- (MS.atom_insert q).
  eapply d_and_right, MS.fiber_member.
  - rewrite <- MS.fiber_shift; mget.
  - eapply subset_member; mget.
Qed.

Theorem bounded_induction k n p (f : Fin k -> Fin n) (J Q D : Fin n) q :
  derives Z.BZC n nil (impl (Z.powerF Q J) (impl (leastF p f J Q D)
    (impl (invariantF p f J q) (propertyF q D)))).
Proof.
  apply d_impl, d_impl, d_impl.
  eapply d_exists_elim; [apply closed_in_context, (MS.bounded_fiber_exists n q J) |].
  cbn [List.map]; unfold shift; rewrite property_rename, least_rename, invariant_rename.
  eapply d_apply.
  - eapply d_apply; [apply closed_in_context, property_from_subset |mget].
  - eapply d_apply.
    + eapply d_apply.
      * eapply d_apply.
        -- eapply d_apply; [apply closed_in_context, least_minimal |mget].
        -- mget.
      * eapply d_apply; [apply closed_in_context, MS.fiber_subset |mget].
    + eapply invariant_apply; mget.
Qed.

Print Assumptions invariant_apply.
Print Assumptions property_from_subset.
Print Assumptions bounded_induction.
End MaterialClosureInduction.
