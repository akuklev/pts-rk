(** Public types and transitive assumptions for the bounded ORIGINAL typing
    and context well-formedness judgments, and the uniform family-rank guard.
    Candidate existence has material BZC deductions; agreement is proved in
    native Ens metatheory and does not finish the full material reduction. *)
From PTSrkModel Require Import BoundedTypingRules BoundedTyping
  BoundedWellFormed BoundedDenotationRanks ModelSoundness.
Module TR := BoundedTypingRules.BoundedTypingRules.
Module BT := BoundedTyping.BoundedTyping.
Module WF := BoundedWellFormed.BoundedWellFormed.
Module DR := BoundedDenotationRanks.BoundedDenotationRanks.

Check TR.lt_formula_correct.
Check TR.le_formula_correct.
Check TR.rank_formula_correct.
Check TR.node_formula_correct.
Check TR.recursive_node_correct.
Check TR.scoped_instance.
Check TR.rank_codes_correct.
Check TR.body_cases_correct.
Check BT.typing_cases_correct.
Check BT.typing_step_correct.
Check BT.typing_relation_unfold.
Check BT.body_cases_sound.
Check BT.typing_relation_reconstruct.
Check BT.typing_relation_sound.
Check BT.typing_relation_complete.
Check BT.typing_formula_graph.
Check BT.original_typing_formula_correct.
Check BT.original_typing_formula_reconstruct.
Check BT.typing_candidate_exists_in_BZC.
Check WF.wf_cases_correct.
Check WF.wf_step_correct.
Check WF.wf_relation_reconstruct.
Check WF.wf_relation_complete.
Check WF.wf_formula_graph.
Check WF.original_wf_formula_correct.
Check WF.original_wf_formula_reconstruct.
Check WF.wf_candidate_exists_in_BZC.
Check DR.family_values_formula_correct.
Check DR.rank_guard_formula_correct.
Check DR.uniform_family_formula_correct.
Check ModelSoundness.original_typing_sound.

Print Assumptions TR.lt_formula_correct.
Print Assumptions TR.le_formula_correct.
Print Assumptions TR.rank_formula_correct.
Print Assumptions TR.node_formula_correct.
Print Assumptions TR.recursive_node_correct.
Print Assumptions TR.scoped_instance.
Print Assumptions TR.rank_codes_correct.
Print Assumptions TR.body_cases_correct.
Print Assumptions BT.typing_cases_correct.
Print Assumptions BT.typing_step_correct.
Print Assumptions BT.typing_relation_unfold.
Print Assumptions BT.body_cases_sound.
Print Assumptions BT.typing_relation_reconstruct.
Print Assumptions BT.typing_relation_sound.
Print Assumptions BT.typing_relation_complete.
Print Assumptions BT.typing_formula_graph.
Print Assumptions BT.original_typing_formula_correct.
Print Assumptions BT.original_typing_formula_reconstruct.
Print Assumptions BT.typing_candidate_exists_in_BZC.
Print Assumptions WF.wf_cases_correct.
Print Assumptions WF.wf_step_correct.
Print Assumptions WF.wf_relation_reconstruct.
Print Assumptions WF.wf_relation_complete.
Print Assumptions WF.wf_formula_graph.
Print Assumptions WF.original_wf_formula_correct.
Print Assumptions WF.original_wf_formula_reconstruct.
Print Assumptions WF.wf_candidate_exists_in_BZC.
Print Assumptions DR.family_values_formula_correct.
Print Assumptions DR.rank_guard_formula_correct.
Print Assumptions DR.uniform_family_formula_correct.
Print Assumptions ModelSoundness.original_typing_sound.
