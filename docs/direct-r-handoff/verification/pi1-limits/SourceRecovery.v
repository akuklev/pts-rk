(** Separate type ascriptions for the fixed, original diagram sentence. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Theories Hilbert EAInterpretation FullNATInterpretation HSetSemantics.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From CutTransfer Require Prefix Transfer.
From FiniteReflection Require Reading.
From Pi1Limits Require Origin ConstructiveOrigin PreorderRecovery.
Import FunctionalSyntax ListNotations.
Unset Implicit Arguments.

Theorem same_margin p (language:formula_wf TH p=true)(closed_p:Hw.Syntax.closed p=true):
 (exists b,@derives 0 [] (Reading.close(Prefix.stage b)p)) <-> Provable TH p.
Proof. exact(ConstructiveOrigin.h_exact p language closed_p). Qed.
Theorem with_extra_order p b (language:formula_wf TH p=true)(closed_p:Hw.Syntax.closed p=true)
 (d:@derives 0 [PreorderRecovery.reflexive;PreorderRecovery.transitive](Reading.close(Prefix.stage b)p)):
 Provable TH p.
Proof. exact(PreorderRecovery.reduction p language closed_p b d). Qed.
Theorem all_margins (classic:h_classical) phi (valid:pi1_pred_sentenceb phi=true):
 (exists m b,@derives 0 [] (Reading.close(Prefix.stage b)(full_nat_translation m phi))) <->
 Provable TEA(ea_superexp_translation phi).
Proof. apply iff_sym,Origin.cut_exact;assumption. Qed.
Print Assumptions same_margin.
Print Assumptions with_extra_order.
Print Assumptions all_margins.
