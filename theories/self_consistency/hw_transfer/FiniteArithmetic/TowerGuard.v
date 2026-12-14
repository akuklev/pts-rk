(** Separate the encoding of a single tower from halving the input and
    relativizing the checker. All witnesses here are Hilbert deductions. *)
From Hw Require Import Syntax Hilbert Theories EAHilbertDelta0 SuperexponentialCut EAInterpretation.
From PTSrk.SelfConsistency Require ArithmeticScopedRenaming ArithmeticDoubleTowerDomain ArithmeticTowerSyntax.
From PTSHw Require HWArithmetic HWCheckerTransfer.
From Bridge Require HilbertGuard.
Module D := ArithmeticDoubleTowerDomain.ArithmeticDoubleTowerDomain.
Module T := ArithmeticTowerSyntax.ArithmeticTowerSyntax.

Definition tower := HWArithmetic.encode T.tower_domain.
Lemma double_from_single (recode:eamm_equivalent tower superexp_cut_template) :
 eamm_equivalent HilbertGuard.local_guard HilbertGuard.incoming_guard.
Proof.
 unfold HilbertGuard.local_guard.
 rewrite (ArithmeticScopedRenaming.ArithmeticScopedRenaming.unary_zero _ D.domain_scope).
 unfold D.domain. rewrite (ArithmeticScopedRenaming.ArithmeticScopedRenaming.unary_zero _ T.domain_scope).
 change (eamm_equivalent (Ex(And (TraceFormulas.half_graph_formula (Var 1)(Var 0)) tower))
   (Ex(And (TraceFormulas.half_graph_formula (Var 1)(Var 0)) superexp_cut_template))).
 apply eamm_equivalent_not,eamm_equivalent_all,eamm_equivalent_not,eamm_equivalent_and;
 [apply eamm_equivalent_refl;reflexivity|exact recode].
Qed.
Definition checker recode step2 :=
 HWCheckerTransfer.checked_source (double_from_single recode) step2.
Print Assumptions double_from_single.
Print Assumptions checker.
