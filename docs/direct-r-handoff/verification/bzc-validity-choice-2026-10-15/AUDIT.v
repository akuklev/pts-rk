(** Native bounded semantic validity and actual formula-defined denotation
    family selection. These are not internal material BZC soundness proofs. *)
From PTSrkModel Require Import BoundedDenotationInterface BoundedSemanticValidity
  BoundedDenotationChoice ModelSoundness.
Module DI := BoundedDenotationInterface.BoundedDenotationInterface.
Module BV := BoundedSemanticValidity.BoundedSemanticValidity.
Module DC := BoundedDenotationChoice.BoundedDenotationChoice.

Check DI.judgment_instance.
Check DI.denotation_formula_correct.
Check DI.decoded_member_correct.
Check BV.extension_case_correct.
Check BV.step_correct.
Check BV.validity_formula_graph.
Check BV.validity_candidate_exists_in_BZC.
Set Printing Implicit.
Check BV.relation_sound.
Check BV.relation_complete.
Check BV.original_validity_formula_correct.
Check BV.validity_formula_reconstruct.
Check DC.family_formula_graph.
Check DC.original_family_formula_correct.
Check DC.selected_denotation_family.
Check DC.bounded_denotation_family_choice.
Check DC.product_realization_from_formula_choice.
Check DC.lambda_realization_from_formula_choice.
Check ModelSoundness.original_typing_sound.
Unset Printing Implicit.

Print Assumptions DI.judgment_instance.
Print Assumptions DI.denotation_formula_correct.
Print Assumptions DI.decoded_member_correct.
Print Assumptions BV.extension_case_correct.
Print Assumptions BV.step_correct.
Print Assumptions BV.validity_formula_graph.
Print Assumptions BV.validity_candidate_exists_in_BZC.
Print Assumptions BV.relation_sound.
Print Assumptions BV.relation_complete.
Print Assumptions BV.original_validity_formula_correct.
Print Assumptions BV.validity_formula_reconstruct.
Print Assumptions DC.family_formula_graph.
Print Assumptions DC.original_family_formula_correct.
Print Assumptions DC.selected_denotation_family.
Print Assumptions DC.bounded_denotation_family_choice.
Print Assumptions DC.product_realization_from_formula_choice.
Print Assumptions DC.lambda_realization_from_formula_choice.
Print Assumptions ModelSoundness.original_typing_sound.
