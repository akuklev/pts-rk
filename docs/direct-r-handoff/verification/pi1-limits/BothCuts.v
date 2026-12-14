(** Inspect both original empty-context typing conclusions and each fixed
    checker premise independently of the compiler packaging. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith.
From Hw Require Import Theories Syntax Hilbert ProofCode EAInterpretation HFullNatGraphLaws.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From CutTransfer Require Transfer.
From Pi1Limits Require GraphCertificate GraphSuccessors SumArithmeticSeed ZeroMarginChecked
 RelativeSumWords RelativeSumForward.
Local Open Scope nat_scope.
Theorem single
 (add:Provable TH hfg_add_successor_statement)(mul:Provable TH hfg_mul_successor_statement)
 (exp:Provable TH hfg_exp_successor_statement) phi (ok:pi1_pred_sentenceb phi=true)
 (pr:Provable TEA(ea_superexp_translation phi)):
 sigT(fun m:nat=>sigT(fun stage:nat=>forall b,stage<=b ->
 {t:Term nat 0 | @typ nat RankSorts 0 ε t (Transfer.classifier phi m b)})).
Proof. exact(GraphSuccessors.single add mul exp phi ok pr). Qed.
Theorem zero (n:nat)(word:N)(scalar:check_code_for TH (GraphCertificate.sentence n)word=true)
 (pairs:forall op,exists w,check_code_for TEA(SumArithmeticSeed.formula_at op)w=true)
 (laws:forall slot,exists w,check_code_for TH(ZeroMarginChecked.sentence slot)w=true)
 phi (ok:pi1_pred_sentenceb phi=true)(pr:Provable TEA(ea_double_superexp_translation phi)):
 sigT(fun stage:nat=>forall b,stage<=b -> {t:Term nat 0 | @typ nat RankSorts 0 ε t (Transfer.classifier phi 0 b)}).
Proof.
 pose(pay:=RelativeSumWords.Build_inputs (ex_intro _ n(ex_intro _ word scalar)) pairs laws).
 exact(projT2(RelativeSumForward.calibrated pay phi ok pr)).
Qed.
Print Assumptions single.
Print Assumptions zero.
