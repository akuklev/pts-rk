(** At a prescribed margin only that margin is available for the parameters.
    In particular, the 2S transfer must supply the zero-margin instance. *)
From Stdlib Require Import Arith.PeanoNat.
From Hw Require Import Syntax Theories Hilbert HSetoidSemantics FullNATInterpretation
  HFiniteMarginSemantics HFiniteMarginConsequence CertifiedProofSearch.
From CutTransfer Require Transfer.
From Pi1Limits Require RelativeDomain RelativeMatrix RelativeHLogic RelativeRecovery
  ExplodingH ConstructiveMargin.
Unset Implicit Arguments.

Definition valid n k q := forall (B : Prop) M v, RelativeRecovery.laws B M ->
  (forall i, i < k -> RelativeDomain.margin B M n (v i)) ->
  RelativeRecovery.interpret B M v (RelativeMatrix.matrix q).

Theorem exact_at n k q (wf : formula_wf TPred q = true) (sc : scoped k q = true)
    (bd : bounded q) :
  valid n k q <-> Provable TH (full_nat_translation n (hfm_prefix k q)).
Proof.
  split.
  - intros all. destruct (hfm_prefix_shape k q) as [lang scope].
    apply ExplodingH.completeness.
    + apply full_nat_translation_language. now rewrite lang.
    + apply full_nat_translation_scoped. unfold closed.
      now rewrite scope, Nat.add_0_r.
    + intros B M hm v. apply (ConstructiveMargin.prefix B M n k q v).
      intros tau fit _. apply (proj2 (RelativeMatrix.absolute B M hm q bd n k tau wf sc fit)).
      exact (all B M tau hm fit).
  - intros d B M v hm fit. pose (tail := fun i => v (k+i)).
    pose (all := RelativeHLogic.sound B M hm _ d tail).
    apply (proj1 (RelativeMatrix.absolute B M hm q bd n k v wf sc fit)).
    exact (ConstructiveMargin.specialize B M n k q tail all v fit (fun _ => eq_refl)).
Qed.

Definition witnesses n k q (wf : formula_wf TPred q = true) (sc : scoped k q = true)
    (bd : bounded q) (ok : valid n k q) :
  Transfer.family (full_nat_translation n (hfm_prefix k q)).
Proof.
  pose (d := proj1 (exact_at n k q wf sc bd) ok).
  pose (found := certified_single_proof d).
  exact (@Transfer.from_certificate _ _ (certificate_ok found)).
Defined.
Print Assumptions exact_at.
Print Assumptions witnesses.
