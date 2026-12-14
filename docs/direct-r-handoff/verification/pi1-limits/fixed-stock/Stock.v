(** Independent readback of the fixed stock from its positive binary code. *)
From Stdlib Require Import Lists.List Bool.Bool NArith.NArith Arith.PeanoNat.
From Hw Require Import Theories Syntax Hilbert ProofCode BinaryCodec EAInterpretation HFullNatGraphLaws.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From CutTransfer Require Transfer.
From Pi1Limits Require Import RelativeSumLocal.
From Pi1Limits Require TransferStock TransferBasis TransferRecurrence HZeroWords
  SumArithmeticSeed ZeroMarginLaws RelativeCardReadSingle.
From Pi1LimitsProbe Require Basis.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition expected : list (N -> bool) :=
 let ea := fun op => check_code_for TEA (SumArithmeticSeed.formula_at op) in
 let rec := fun c => check_code_for TH (ZeroMarginLaws.sentence c) in
 let atom := fun op => check_code_for TH (RelativeSumLocal.sentence op) in
 [ea equal; ea is_zero; ea order; ea next; ea power; ea plus; ea times;
  rec ZeroMarginLaws.addS; rec ZeroMarginLaws.mulS; rec ZeroMarginLaws.expS;
  atom equal; atom is_zero; atom order; atom next; atom power; atom plus; atom times;
  check_code_for TH RelativeSumLocal.subpairs; check_code_for TH RelativeSumLocal.covering].

Lemma slots_at m : map (TransferBasis.check m) TransferStock.slots = expected.
Proof. reflexivity. Qed.

Theorem exactly_19 code : TransferStock.accepts code = true <->
 exists ws, code_bits code = Basis.payload ws /\
   Forall2 (fun test w => test w = true) expected ws /\ length ws = 19.
Proof.
 unfold TransferStock.accepts; rewrite Basis.all_words, slots_at.
 split.
 - intros [ws [rep valid]]. exists ws; split; [exact rep|]. split; [exact valid|].
   assert (len : forall (ts:list (N->bool)) xs,
     Forall2 (fun test w=>test w=true) ts xs -> length ts = length xs).
   { intros ts xs v; induction v; cbn; congruence. }
   rewrite <- (len _ _ valid); reflexivity.
 - intros [ws [rep [valid size]]]. exists ws; now split.
Qed.

Theorem trailing code bit tail (ok : TransferStock.accepts code = true) :
 TransferStock.accepts (bits_code (code_bits code ++ bit::tail)) = false.
Proof.
 unfold TransferStock.accepts in *; rewrite code_bits_bits_code; apply Basis.no_extra, ok.
Qed.

Theorem truncation pre bit rest (ok : TransferStock.accepts (bits_code (pre++bit::rest)) = true) :
 TransferStock.accepts (bits_code pre) = false.
Proof.
 destruct (TransferStock.accepts (bits_code pre)) eqn:e; [|reflexivity].
 pose proof (trailing (bits_code pre) bit rest e) as impossible.
 rewrite code_bits_bits_code, ok in impossible; discriminate.
Qed.

Theorem wrong_count ws (wrong : length ws <> 19) :
 TransferStock.accepts (bits_code (Basis.payload ws)) = false.
Proof.
 unfold TransferStock.accepts; rewrite code_bits_bits_code.
 apply Basis.framed_count; intro len; apply wrong; symmetry; exact len.
Qed.

Theorem incomplete_word ws :
 TransferStock.accepts (bits_code (Basis.payload ws ++ [true])) = false.
Proof. unfold TransferStock.accepts; rewrite code_bits_bits_code; apply Basis.unfinished. Qed.

Theorem extra_header m ws (len : length ws = 19) :
 TransferStock.accepts (bits_code (nat_bits m ++ Basis.payload ws)) = false.
Proof.
 change (TransferStock.accepts (bits_code (Basis.payload (N.of_nat m :: ws))) = false).
 apply wrong_count; cbn; rewrite len; discriminate.
Qed.

Definition zero_laws :
 Provable TH (ZeroMarginLaws.sentence ZeroMarginLaws.add0) /\
 Provable TH (ZeroMarginLaws.sentence ZeroMarginLaws.mul0) /\
 Provable TH (ZeroMarginLaws.sentence ZeroMarginLaws.exp0) :=
 conj HZeroWords.addition (conj HZeroWords.multiplication HZeroWords.power).

Definition scalar_from_three :
 Provable TH hfg_add_successor_statement -> Provable TH hfg_mul_successor_statement ->
 Provable TH hfg_exp_successor_statement -> RelativeCardReadSingle.uniform_graphs :=
 TransferRecurrence.graphs.

Definition original_families (code:positive) (accepted:TransferStock.accepts code=true) :
 prod (forall phi, pi1_pred_sentenceb phi=true -> Provable TEA (ea_superexp_translation phi) ->
    sigT (fun m:nat => sigT (fun stage:nat => forall b, stage<=b ->
       {t:Term nat 0 | @typ nat RankSorts 0 ε t (Transfer.classifier phi m b)})))
  (forall phi, pi1_pred_sentenceb phi=true -> Provable TEA (ea_double_superexp_translation phi) ->
    sigT (fun stage:nat => forall b, stage<=b ->
       {t:Term nat 0 | @typ nat RankSorts 0 ε t (Transfer.classifier phi 0 b)})) :=
 (fun phi legal src => TransferStock.compile code accepted false phi legal src,
  fun phi legal src => projT2 (TransferStock.compile code accepted true phi legal src)).

Print Assumptions exactly_19.
Print Assumptions trailing.
Print Assumptions truncation.
Print Assumptions wrong_count.
Print Assumptions incomplete_word.
Print Assumptions extra_header.
Print Assumptions zero_laws.
Print Assumptions scalar_from_three.
Print Assumptions original_families.
