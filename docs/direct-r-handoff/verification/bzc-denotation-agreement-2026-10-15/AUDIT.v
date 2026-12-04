(** Fresh public types and assumptions for native soundness/completeness of
    the actual bounded least relation at the SAME original semantic value.
    These are Ens agreement theorems, not material BZC soundness deductions. *)
From PTSrkModel Require Import BoundedDenotationSoundness BoundedDenotation ModelSoundness.
Module DS := BoundedDenotationSoundness.BoundedDenotationSoundness.
Module BD := BoundedDenotation.BoundedDenotation.

Check DS.product_step_sound.
Check DS.lambda_step_sound.
Check DS.application_step_sound.
Check DS.cases_sound.
Check DS.cases_extensional.
Check DS.step_native.
Check DS.reference_closed.
Check DS.relation_sound.
Check DS.original_denotation_formula_sound.
Check BD.graph_relation_complete.
Check BD.relation_complete.
Check BD.original_relation_correct.
Set Printing Implicit.
Check BD.original_denotation_formula_correct.
Check BD.bounded_original_typing_sound.
Check ModelSoundness.original_typing_sound.
Unset Printing Implicit.

Print Assumptions DS.product_step_sound.
Print Assumptions DS.lambda_step_sound.
Print Assumptions DS.application_step_sound.
Print Assumptions DS.cases_sound.
Print Assumptions DS.cases_extensional.
Print Assumptions DS.step_native.
Print Assumptions DS.reference_closed.
Print Assumptions DS.relation_sound.
Print Assumptions DS.original_denotation_formula_sound.
Print Assumptions BD.graph_relation_complete.
Print Assumptions BD.relation_complete.
Print Assumptions BD.original_relation_correct.
Print Assumptions BD.original_denotation_formula_correct.
Print Assumptions BD.bounded_original_typing_sound.
Print Assumptions ModelSoundness.original_typing_sound.
