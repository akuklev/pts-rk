(** The same admitted table realizes the two universal axioms and the
    requested ordinal prefix. Its membership columns omit the singleton {1}. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From SelectedModel Require Certificate.
From ModelData Require Extensional.
From ModelPacking Require Registers.
From TableHierarchy Require Language Endpoint.
From OrdinalTable Require Read.
From Uniform Require Import Language GroundLogic.
From SeparationTest Require OrdinalRows Admission Source Negative.
Import ListNotations FirstOrder FunctionalSyntax.
Module L := TableHierarchy.Language.

Theorem positive k :
 proves (OrdinalRows.tuple k) Certificate.check /\
 proves (OrdinalRows.env k) (L.sentence Extensional.claim) /\
 proves (OrdinalRows.env k) (L.sentence L.claim) /\
 (forall i,i<=k -> proves (OrdinalRows.env k) (L.sentence(Hw.Syntax.Ex(Theories.numeral i)))).
Proof.
 pose proof (Admission.checked k) as bank. split;[exact bank|].
 assert (geometry:proves (OrdinalRows.env k) Certificate.geometry).
 { intros n G. pose proof (conjunction_left _ _ _ _ (bank n G)) as d.
   change (derives G(fm(names(OrdinalRows.tuple k))(Registers.later Certificate.geometry))) in d.
   now rewrite (Registers.formula_at _ n _ (names(OrdinalRows.env k)) (fun _=>eq_refl)) in d. }
 split;[intros n G;apply Extensional.from_checked;
   [exact(conjunction_left _ _ _ _ (geometry n G))|exact(conjunction_right _ _ _ _ (geometry n G))]|].
 split;[intros n G;apply Endpoint.from_checked;exact(conjunction_left _ _ _ _ (geometry n G))|].
 intros i fit n G;apply (Read.axiom_at G (names(OrdinalRows.tuple k)) (names(OrdinalRows.env k)) i).
 - repeat split;reflexivity.
 - exact(conjunction_right _ _ _ _ (bank n G)).
 - exact(le_yes (OrdinalRows.tuple k) (N i)(V 0) fit n G).
Qed.

Theorem separation_control k (two:2<=k) :
 proves (OrdinalRows.tuple k) Certificate.check /\
 proves (OrdinalRows.env k) (L.sentence Extensional.claim) /\
 proves (OrdinalRows.env k) (L.sentence L.claim) /\
 (forall i,i<=k -> proves (OrdinalRows.env k) (L.sentence(Hw.Syntax.Ex(Theories.numeral i)))) /\
 rejects (OrdinalRows.env k) (L.sentence Source.claim).
Proof.
 destruct (positive k) as [check [ext [hier nums]]].
 split;[exact check|split;[exact ext|split;[exact hier|split;[exact nums|]]]].
 apply (Negative.at_rows (OrdinalRows.env k) two),OrdinalRows.member.
Qed.
Print Assumptions positive.
Print Assumptions separation_control.
