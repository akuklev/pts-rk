(** The project’s functional interpretation of R supplies an annotated term
    and its original typing derivation at the proof-specific classifier. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R.functional Require DirectRFirstOrder DirectRTheorem7.
From RankFragmentTarget Require Instance.

Definition classifier classic :=
  DirectRFirstOrder.FirstOrder.sentence_translation (Instance.sentence classic).

Definition witness classic :
  {t : Term nat 0 | @typ nat RankSorts 0 ε t (classifier classic)} :=
  DirectRTheorem7.Theorem7.effective_deduction _ (Instance.exact_target classic).

Print Assumptions witness.
