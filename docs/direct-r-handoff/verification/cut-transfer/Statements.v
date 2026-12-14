From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Hw Require Import Theories EAInterpretation FullNATInterpretation HSetSemantics.
From Interpretation_of_R.functional Require Import DirectRFirstOrder.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix Transfer Ground Examples.

Definition J phi m b := FirstOrder.sentence_translation
  (Reading.close (Prefix.stage b) (full_nat_translation m phi)).

Definition on_S (classic : h_classical) phi (valid : pi1_pred_sentenceb phi = true)
  (d : Provable TEA (ea_superexp_translation phi)) :
  sigT (fun m => sigT (fun first : nat => forall b, first <= b ->
    {t : Term nat 0 | @typ nat RankSorts 0 ε t (J phi m b)})) :=
  @Transfer.single_cut classic phi valid d.

Definition on_2S (classic : h_classical) phi (valid : pi1_pred_sentenceb phi = true)
  (d : Provable TEA (ea_double_superexp_translation phi)) :
  sigT (fun first : nat => forall b, first <= b ->
    {t : Term nat 0 | @typ nat RankSorts 0 ε t (J phi 0 b)}) :=
  @Transfer.double_cut classic phi valid d.

Print Assumptions on_S.
Print Assumptions on_2S.
