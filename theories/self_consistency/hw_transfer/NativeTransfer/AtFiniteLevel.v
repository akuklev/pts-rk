(** The PTS checker sentence at any chosen external finite diagram. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.SelfConsistency Require Import ElementaryArithmetic ArithmeticCutCheckerTrace.
From Interpretation_of_R.functional Require DirectRFirstOrder.
From Hw Require Import Theories ProofCode.
From NativeTransfer Require Import PTSTransfer.
From Robinson Require ModelDiagram FinitePTS.
Import ListNotations.

Lemma step2_h_provable (classic : forall P : Prop, ~~P -> P)
    (d : ElementaryArithmetic.derives [] ArithmeticCutCheckerTrace.consistency) :
    Provable TH target.
Proof.
  destruct (transfer_step2 classic d []) as [output [_ [_ [_ ok]]]].
  eapply code_checker_sound; exact ok.
Qed.

Definition step2_at_finite_level (classic : forall P : Prop, ~~P -> P)
    (d : ElementaryArithmetic.derives [] ArithmeticCutCheckerTrace.consistency)
    m rho :
  {c : Term nat 0 | @typ nat RankSorts 0 ε c
       (DirectRFirstOrder.FirstOrder.sentence_translation (ModelDiagram.sentence m rho target))} :=
  FinitePTS.base_theorem_witness m rho target (step2_h_provable classic d).

Print Assumptions step2_at_finite_level.
