(** Public types and transitive assumptions for the complete positive bounded
    denotation operator. Its candidate-existence instance is a material BZC
    deduction. One-step agreement is native Ens metatheory; agreement of the
    least closure with original denotation and material soundness remain open. *)
From PTSrkModel Require Import BoundedDenotationGuards BoundedDenotationRules
  ModelSoundness.
Module DG := BoundedDenotationGuards.BoundedDenotationGuards.
Module DR := BoundedDenotationRules.BoundedDenotationRules.

Check DG.uniform_formula_correct.
Check DG.product_formula_correct.
Check DG.lambda_formula_correct.
Check DG.application_formula_correct.
Check DR.product_case_correct.
Check DR.lambda_case_correct.
Check DR.application_case_correct.
Check DR.cases_correct.
Check DR.step_correct.
Check DR.relation_unfold.
Check DR.original_cases_correct.
Check DR.relation_closed.
Check DR.relation_minimal.
Check DR.judgment_formula_correct.
Check DR.denotation_candidate_exists_in_BZC.
Check ModelSoundness.original_typing_sound.

Print Assumptions DG.uniform_formula_correct.
Print Assumptions DG.product_formula_correct.
Print Assumptions DG.lambda_formula_correct.
Print Assumptions DG.application_formula_correct.
Print Assumptions DR.product_case_correct.
Print Assumptions DR.lambda_case_correct.
Print Assumptions DR.application_case_correct.
Print Assumptions DR.cases_correct.
Print Assumptions DR.step_correct.
Print Assumptions DR.relation_unfold.
Print Assumptions DR.original_cases_correct.
Print Assumptions DR.relation_closed.
Print Assumptions DR.relation_minimal.
Print Assumptions DR.judgment_formula_correct.
Print Assumptions DR.denotation_candidate_exists_in_BZC.
Print Assumptions ModelSoundness.original_typing_sound.
