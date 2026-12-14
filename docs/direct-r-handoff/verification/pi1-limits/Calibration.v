(** The antecedent is a numerical margin and one proof word in the original
    H checker. Both are selected before an arbitrary EA input is supplied. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith.
From Hw Require Import Theories Syntax Hilbert ProofCode HSetSemantics EAInterpretation
 FullNATInterpretation HFiniteMarginSemantics HFiniteMarginConsequence
 HSetoidCardinalOperations HFullNatGraphs.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From CutTransfer Require Transfer.
From Pi1Limits Require GraphCertificate CalibratedForward.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Definition law := Hw.Syntax.Imp (Hw.Syntax.Not(Hw.Syntax.Eq(Hw.Syntax.Var 3)(Hw.Syntax.Var 4)))
 (And(Iff h_full_nat_exp_template hcs_exponent_template)
 (And(Iff h_full_nat_add_template hcs_addition_template)(Iff h_full_nat_mul_template hcs_multiplication_template))).
Definition word_ok n := check_code_for TH (hfm_prefix 5 (Hw.Syntax.Imp(hfm_witnesses 5 n)law)).
Theorem checked_basis (n:nat)(word:N)(ok:word_ok n word=true)
 phi (legal:pi1_pred_sentenceb phi=true)(source:Provable TEA(ea_superexp_translation phi)):
 sigT(fun margin:nat=>sigT(fun stage:nat=>forall b,stage<=b ->
 {t:Term nat 0 | @typ nat RankSorts 0 ε t (Transfer.classifier phi margin b)})).
Proof. exact(CalibratedForward.single (ex_intro _ n(ex_intro _ word ok))phi legal source). Qed.
Definition existence (classic:h_classical):exists n word,word_ok n word=true :=
 CalibratedForward.seed_exists classic.
Print Assumptions checked_basis.
Print Assumptions existence.
