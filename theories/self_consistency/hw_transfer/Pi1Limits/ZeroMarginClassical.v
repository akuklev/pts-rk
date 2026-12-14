(** Recover the omitted small-model case from the very same witnessed SUM
    proof, by testing it on the ordinary cofinal canonical H models. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories Hilbert EAInterpretation HSetSemantics HSetoidSemantics
 HStandardNumerals FullNATInterpretation SumInterpretation HSumTransfer
 HFullNatSubpairs HFullNatSumAgreement HNativeFullNatSuppliers HModelCompleteness.
From AppendixA Require FiniteModel.
From FiniteReflection Require Trace.
From Pi1Reification Require Levels Numerals.
Unset Implicit Arguments.

Section Transfer.
Variable classic:h_classical.
Variable phi:Hw.Syntax.formula.
Variable n:nat.
Hypothesis accepted:pi1_pred_sentenceb phi=true.
Hypothesis witness:Provable TH(full_nat_translation n(sum_translation phi)).

Lemma large M (hm:hs_model M) (number:exists x,hsn_numeral M (2*n) x) v:
 hs_formula_denote M v(full_nat_translation 0 phi).
Proof.
 exact(hst_large_domain_transfer M classic hm (hn_full_nat_add_laws classic)
   (hfs_subpair_laws M classic hm (hn_full_nat_add_laws classic))
   (hfs_natural_atomic_agreement M classic hm (hn_full_nat_add_laws classic)
    (hn_full_nat_mul_laws classic)(hn_full_nat_exp_laws classic))
   n phi number accepted witness v).
Qed.
Theorem standard:Levels.truth phi.
Proof.
 apply(proj1(Levels.cofinal_truth classic phi accepted 0)).
 intro lower;exists(lower+2*n);split;[lia|].
 apply large;[apply FiniteModel.base_model|].
 exists(FiniteModel.ordinal_element (lower+2*n) (2*n) ltac:(lia)).
 apply Trace.ordinal_name,classic.
Qed.
Theorem remove:Provable TH(full_nat_translation 0 phi).
Proof.
 destruct(Numerals.target_shape phi 0 accepted)as [wf sc].
 apply(@h_model_semantic_completeness classic _ wf sc);intros M hm v.
 apply classic;intro deny.
 apply (deny (Levels.small_domain classic phi accepted standard M hm (2*n)
    (fun present => deny(large M hm present v)) 0 v)).
Qed.
End Transfer.
Print Assumptions standard.
Print Assumptions remove.
