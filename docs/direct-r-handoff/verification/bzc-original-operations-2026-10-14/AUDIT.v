(** Public types and transitive assumptions for original context lookup,
    substitution, reduction and conversion. This does not derive the complete
    denotation operator or the original soundness argument inside BZC. *)
From PTSrkModel Require Import BoundedContextLookup BoundedSubstitution
  BoundedReduction BoundedConversion ModelSoundness.
Module BL := BoundedContextLookup.BoundedContextLookup.
Module BS := BoundedSubstitution.BoundedSubstitution.
Module BR := BoundedReduction.BoundedReduction.
Module BV := BoundedConversion.BoundedConversion.

Check BL.lookup_cases_correct.
Check BL.lookup_step_correct.
Check BL.context_lookup_sound.
Check BL.context_lookup_complete.
Check BL.context_lookup_correct.
Check BL.context_lookup_formula_graph.
Check BL.original_context_lookup_formula_correct.
Check BL.lookup_candidate_exists_in_BZC.
Check BS.quad_formula_correct.
Check BS.variable_substitution_sound.
Check BS.variable_substitution_complete.
Check BS.variable_substitution_correct.
Check BS.term_substitution_sound.
Check BS.term_substitution_complete.
Check BS.original_subst_at_correct.
Check BS.original_subst_correct.
Check BS.substitution_formula_graph.
Check BS.original_subst_at_formula_correct.
Check BS.original_subst_formula_correct.
Check BS.variable_candidate_exists_in_BZC.
Check BS.term_candidate_exists_in_BZC.
Check BR.reduction_cases_correct.
Check BR.reduction_relation_sound.
Check BR.reduction_relation_complete.
Check BR.original_step_correct.
Check BR.reduction_formula_graph.
Check BR.original_step_formula_output_correct.
Check BR.original_step_formula_correct.
Check BR.reduction_candidate_exists_in_BZC.
Check BV.path_cases_correct.
Check BV.path_relation_sound.
Check BV.path_relation_complete.
Check BV.path_formula_graph.
Check BV.original_path_formula_output_correct.
Check BV.conversion_formula_graph.
Check BV.original_conversion_formula_correct.
Check BV.path_candidate_exists_in_BZC.
Check ModelSoundness.original_typing_sound.

Print Assumptions BL.lookup_cases_correct.
Print Assumptions BL.lookup_step_correct.
Print Assumptions BL.context_lookup_sound.
Print Assumptions BL.context_lookup_complete.
Print Assumptions BL.context_lookup_correct.
Print Assumptions BL.context_lookup_formula_graph.
Print Assumptions BL.original_context_lookup_formula_correct.
Print Assumptions BL.lookup_candidate_exists_in_BZC.
Print Assumptions BS.quad_formula_correct.
Print Assumptions BS.variable_substitution_sound.
Print Assumptions BS.variable_substitution_complete.
Print Assumptions BS.variable_substitution_correct.
Print Assumptions BS.term_substitution_sound.
Print Assumptions BS.term_substitution_complete.
Print Assumptions BS.original_subst_at_correct.
Print Assumptions BS.original_subst_correct.
Print Assumptions BS.substitution_formula_graph.
Print Assumptions BS.original_subst_at_formula_correct.
Print Assumptions BS.original_subst_formula_correct.
Print Assumptions BS.variable_candidate_exists_in_BZC.
Print Assumptions BS.term_candidate_exists_in_BZC.
Print Assumptions BR.reduction_cases_correct.
Print Assumptions BR.reduction_relation_sound.
Print Assumptions BR.reduction_relation_complete.
Print Assumptions BR.original_step_correct.
Print Assumptions BR.reduction_formula_graph.
Print Assumptions BR.original_step_formula_output_correct.
Print Assumptions BR.original_step_formula_correct.
Print Assumptions BR.reduction_candidate_exists_in_BZC.
Print Assumptions BV.path_cases_correct.
Print Assumptions BV.path_relation_sound.
Print Assumptions BV.path_relation_complete.
Print Assumptions BV.path_formula_graph.
Print Assumptions BV.original_path_formula_output_correct.
Print Assumptions BV.conversion_formula_graph.
Print Assumptions BV.original_conversion_formula_correct.
Print Assumptions BV.path_candidate_exists_in_BZC.
Print Assumptions ModelSoundness.original_typing_sound.
