From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat.
From Hw Require Import Theories Syntax Hilbert EAInterpretation HFiniteMarginSemantics
 HSetoidSemantics HSetoidScopedSemantics FullNATInterpretation EAHilbertDelta0 SuperexponentialCut.
From Hw.generated Require Import HFullNatGraphSyntax.
From PTSHw Require HWArithmetic.
From CutTransfer Require Ground Transfer.
From Bridge Require HilbertGuard.
From FiniteArithmetic Require Quantifiers GraphTable Boundary LevelTwo GuardedUse TowerGuard UniversalOrder.
Import ListNotations.
Local Open Scope nat_scope.

(* One true addition and one false power in the exact level-two structure. *)
Example two_plus :
 hs_template_denote (GraphTable.F.model 2)
  [GraphTable.slot 2 1; GraphTable.slot 2 1; GraphTable.slot 2 2] h_full_nat_add_template.
Proof. exact(proj2 (GraphTable.lookup 2 1 1 2 GraphTable.plus LevelTwo.level_two
 ltac:(repeat constructor) ltac:(repeat constructor) ltac:(repeat constructor)) eq_refl). Qed.
Example bad_power :
 ~hs_template_denote (GraphTable.F.model 2)
  [GraphTable.slot 2 2; GraphTable.slot 2 2] h_full_nat_exp_template.
Proof. intro h;pose proof(proj1 (GraphTable.lookup 2 2 0 2 GraphTable.power LevelTwo.level_two
 ltac:(repeat constructor) ltac:(repeat constructor) ltac:(repeat constructor)) h)as eq;discriminate. Qed.

Definition nested p := All(Imp(le(Var 0)(Var 1))(All(Imp(le(Var 0)(Var 1))p))).
Example order_read k m : Quantifiers.accurate k m(nested(le(Var 0)(Var 2))).
Proof. apply Quantifiers.correspondence;repeat constructor. Qed.
Example at_both_cuts_or_one_stage m :
 (Provable TEA(ea_superexp_translation (All(All(le(Var 1)(Var 0))))) <-> (1=0)) /\
 (Provable TEA(ea_double_superexp_translation (All(All(le(Var 1)(Var 0))))) <-> (1=0)) /\
 ((exists b,inhabited(Transfer.closed_at(Transfer.classifier(All(All(le(Var 1)(Var 0))))m b))) <-> (1=0)).
Proof. apply (UniversalOrder.characterization 2 1 0);repeat constructor. Qed.
Example syntactic m : Transfer.family(full_nat_translation m (All(All(Imp
 (All(Imp(le(Var 0)(Var 2))(Rel3 0 (Var 0)(Var 1)(Var 2))))
 (Imp(le(Var 0)(Var 1))(Rel3 0 (Var 0)(Var 0)(Var 1))))))).
Proof. exact(GuardedUse.family (Rel3 0 (Var 0)(Var 1)(Var 2)) eq_refl m). Qed.
Example half : eamm_equivalent TowerGuard.tower superexp_cut_template ->
 eamm_equivalent HilbertGuard.local_guard double_superexp_cut_template.
Proof. exact TowerGuard.double_from_single. Qed.
Print Assumptions two_plus.
Print Assumptions bad_power.
Print Assumptions order_read.
Print Assumptions at_both_cuts_or_one_stage.
Print Assumptions syntactic.
Print Assumptions half.

From FiniteArithmetic Require Checker.
From FiniteReflection Require Trace Witness.
From RankFragmentTarget Require Instance.
From PTSrk Require Import -(notations) Context Typing Ranks.
From Interpretation_of_R Require DirectRCommonCodes.
Example same_classifier classic :
 Checker.classifier (Hilbert.certificate (Instance.source classic)) = Witness.classifier classic.
Proof. reflexivity. Qed.
Example same_refutation cert (ok:Theories.check_proof TH cert FiniteReflection.Trace.target=true) p w
 (hit:FiniteReflection.Trace.accepts p w)(model:GraphTable.test(Nat.max p w)=true) :
 @typ nat RankSorts 0 ε
 (PTSrk.Syntax.app (proj1_sig(Checker.negative cert ok p w hit model))(proj1_sig(Checker.positive cert ok)))
 DirectRCommonCodes.CommonCodes.Bottom.
Proof. apply Checker.application. Qed.
Print Assumptions same_classifier.
Print Assumptions same_refutation.

From FiniteArithmetic Require ZeroGraphs Addition.
Example fourth_column k x z (hx:x<=k)(room:4<=k)(hz:z<=k) :
 hs_template_denote (GraphTable.F.model k)
 [GraphTable.slot k x;GraphTable.slot k 4;GraphTable.slot k z] h_full_nat_add_template <-> x+4=z.
Proof. exact(Addition.first_five k x 4 z ltac:(repeat constructor) hx room hz). Qed.
Example empty_power k z (fit:z<=k) :
 hs_template_denote (GraphTable.F.model k)
 [GraphTable.slot k 0;GraphTable.slot k z] h_full_nat_exp_template <-> 1=z.
Proof. exact(ZeroGraphs.power k z fit). Qed.
Print Assumptions fourth_column.
Print Assumptions empty_power.
