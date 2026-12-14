(** Translation of the *deduction*, including its hypotheses, into the
    Hilbert calculus for Hw's TEA.  The degree is chosen in the metatheory. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic.
From Hw Require Import Theories Hilbert LogicalCertificates TheoryHilbertContext CertifiedProofSearch.
From PTSHw Require Import HWDeduction HWArithmetic.
From Pi1Limits Require FixedDegreeBottom.

Definition under_hypotheses G p (d : ElementaryArithmetic.derives G p) :
 theory_context_derives TEA (map HWArithmetic.encode G) (HWArithmetic.encode p) :=
 HWDeduction.compile_deduction G p d.

Definition checked_degree (degree : nat) :
 Checked (axiom_formula TEA) (HWArithmetic.encode (FixedDegreeBottom.sentence degree)) :=
 HWDeduction.checked_proof _ (FixedDegreeBottom.universal degree).

Print Assumptions under_hypotheses.
Print Assumptions checked_degree.
