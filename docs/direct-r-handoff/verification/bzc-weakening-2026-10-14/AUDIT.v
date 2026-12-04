(** Public types and transitive assumptions for bounded ORIGINAL weakening.
    This is a dependency of the remaining material typing/denotation guards,
    not a completed interpretation of the whole model inside BZC. *)
From PTSrkModel Require Import BoundedWeakening ModelSoundness.
Module BW := BoundedWeakening.BoundedWeakening.

Check BW.node_formula_correct.
Check BW.recursive_at_correct.
Check BW.bump_index_correct.
Check BW.bump_wr.
Check BW.index_cases_correct.
Check BW.index_relation_sound.
Check BW.index_relation_complete.
Check BW.index_relation_correct.
Check BW.term_relation_sound.
Check BW.term_relation_complete.
Check BW.term_relation_correct.
Check BW.original_shift_correct.
Check BW.original_wr_correct.
Check BW.least_set_correct.
Check BW.weakening_formula_graph.
Check BW.weakening_formula_correct.
Check BW.original_shift_formula_correct.
Check BW.original_wr_formula_correct.
Check BW.index_candidate_exists_in_BZC.
Check BW.term_candidate_exists_in_BZC.
Check ModelSoundness.original_typing_sound.

Print Assumptions BW.node_formula_correct.
Print Assumptions BW.recursive_at_correct.
Print Assumptions BW.bump_index_correct.
Print Assumptions BW.bump_wr.
Print Assumptions BW.index_cases_correct.
Print Assumptions BW.index_relation_sound.
Print Assumptions BW.index_relation_complete.
Print Assumptions BW.index_relation_correct.
Print Assumptions BW.term_relation_sound.
Print Assumptions BW.term_relation_complete.
Print Assumptions BW.term_relation_correct.
Print Assumptions BW.original_shift_correct.
Print Assumptions BW.original_wr_correct.
Print Assumptions BW.least_set_correct.
Print Assumptions BW.weakening_formula_graph.
Print Assumptions BW.weakening_formula_correct.
Print Assumptions BW.original_shift_formula_correct.
Print Assumptions BW.original_wr_formula_correct.
Print Assumptions BW.index_candidate_exists_in_BZC.
Print Assumptions BW.term_candidate_exists_in_BZC.
Print Assumptions ModelSoundness.original_typing_sound.
