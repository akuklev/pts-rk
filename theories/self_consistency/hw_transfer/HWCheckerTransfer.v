(** Actual Hw certificate target for either arithmetic route. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories Hilbert EAInterpretation EAHilbertDelta0 CertifiedProofSearch.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticDomainSyntax ArithmeticFormulaScopes ArithmeticCutCheckerTrace
  ArithmeticDoubleTowerDomain ArithmeticCheckerSubcut.
From PTSHw Require Import HWArithmetic HWFunctionalTarget HWDeduction HWFormulaC HWFormulaAlignment.
Import ListNotations Source ElementaryArithmetic.ElementaryArithmetic ArithmeticDomainSyntax.ArithmeticDomainSyntax.
Local Abbreviation D := ArithmeticDoubleTowerDomain.domain.
Definition guard := HWFunctionalTarget.read_formula double_superexp_cut_template.

Lemma guard_scope : ArithmeticFormulaScopes.formula_scope 1 guard.
Proof. vm_compute; repeat split; repeat constructor. Qed.

Theorem at_native_guard (d : derives [] (relativize guard CheckArith.C)) :
    Provable TEA source_2S.
Proof.
  assert (same : eamm_equivalent (encode guard) double_superexp_cut_template).
  { apply HWFunctionalTarget.formula_roundtrip, double_superexp_cut_language; reflexivity. }
  exact (D_MP (proj1 (source_2S_alignment guard guard_scope same)) (closed_proof _ d)).
Qed.

Definition from_inclusion
    (downward : forall G i j, derives G (Source.Imp (domain_at guard i)
      (Source.Imp (Source.Le (Source.Var j) (Source.Var i)) (domain_at guard j))))
    (included : derives [] (Source.All (Source.Imp (domain_at guard 0) (domain_at D 0))))
    (step2 : derives [] ArithmeticCutCheckerTrace.consistency) : Provable TEA source_2S :=
  at_native_guard (restrict_checker_cut guard downward included step2).

Definition checked_source
    (guards : eamm_equivalent (encode (domain_at D 0)) double_superexp_cut_template)
    (step2 : derives [] ArithmeticCutCheckerTrace.consistency) :
    Checked (axiom_formula TEA) source_2S :=
  certified_single_proof (D_MP (proj1 (consistency_alignment guards)) (closed_proof _ step2)).
Print Assumptions guard_scope.
Print Assumptions from_inclusion.
Print Assumptions checked_source.
