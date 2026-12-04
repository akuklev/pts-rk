(** Fresh explicit type/assumption audit. This does not claim that the model
    denotation has already been instantiated as a bounded rule system. *)
From PTSrkModel Require Import BoundedClosure ModelSoundness.

Check BoundedClosure.BoundedClosure.Rule.
Check BoundedClosure.BoundedClosure.rule_formula_correct.
Check BoundedClosure.BoundedClosure.least_spec.
Check BoundedClosure.BoundedClosure.least_closed.
Check BoundedClosure.BoundedClosure.least_fixed_point.
Check BoundedClosure.BoundedClosure.candidate_exists_in_BZC.
Check BoundedClosure.BoundedClosure.least_closure_from_bounded_separation_and_power.
Check BoundedClosure.BoundedClosure.bounded_closure_induction.
Check ModelSoundness.original_typing_sound.
Check ModelSoundness.sound_nontrivial_model_exists.

Print Assumptions BoundedClosure.BoundedClosure.rule_formula_correct.
Print Assumptions BoundedClosure.BoundedClosure.least_spec.
Print Assumptions BoundedClosure.BoundedClosure.least_closed.
Print Assumptions BoundedClosure.BoundedClosure.least_fixed_point.
Print Assumptions BoundedClosure.BoundedClosure.candidate_exists_in_BZC.
Print Assumptions BoundedClosure.BoundedClosure.least_closure_from_bounded_separation_and_power.
Print Assumptions BoundedClosure.BoundedClosure.bounded_closure_induction.
Print Assumptions ModelSoundness.original_typing_sound.
Print Assumptions ModelSoundness.sound_nontrivial_model_exists.
