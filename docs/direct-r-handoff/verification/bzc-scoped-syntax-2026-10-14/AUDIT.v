(** Public types and transitive assumptions for bounded reconstruction of
    ORIGINAL annotated terms, contexts and valuation tuples. Candidate-existence
    instances are material BZC deductions; this does not yet internalize the
    complete denotation operator or original soundness argument in BZC. *)
From PTSrkModel Require Import BoundedScoping ModelSoundness.
Module BS := BoundedScoping.BoundedScoping.

Check BS.scoped_index_formula_correct.
Check BS.term_cases_correct.
Check BS.term_relation_sound.
Check BS.term_relation_complete.
Check BS.term_formula_graph.
Check BS.term_formula_sound.
Check BS.original_term_formula_correct.
Check BS.term_candidate_exists_in_BZC.
Check BS.context_cases_correct.
Check BS.context_relation_sound.
Check BS.context_relation_complete.
Check BS.context_formula_graph.
Check BS.context_formula_sound.
Check BS.original_context_formula_correct.
Check BS.context_candidate_exists_in_BZC.
Check BS.valuation_cases_correct.
Check BS.valuation_relation_sound.
Check BS.valuation_relation_complete.
Check BS.valuation_formula_graph.
Check BS.valuation_formula_sound.
Check BS.original_valuation_formula_correct.
Check BS.valuation_candidate_exists_in_BZC.
Check ModelSoundness.original_typing_sound.

Print Assumptions BS.scoped_index_formula_correct.
Print Assumptions BS.term_cases_correct.
Print Assumptions BS.term_relation_sound.
Print Assumptions BS.term_relation_complete.
Print Assumptions BS.term_formula_graph.
Print Assumptions BS.term_formula_sound.
Print Assumptions BS.original_term_formula_correct.
Print Assumptions BS.term_candidate_exists_in_BZC.
Print Assumptions BS.context_cases_correct.
Print Assumptions BS.context_relation_sound.
Print Assumptions BS.context_relation_complete.
Print Assumptions BS.context_formula_graph.
Print Assumptions BS.context_formula_sound.
Print Assumptions BS.original_context_formula_correct.
Print Assumptions BS.context_candidate_exists_in_BZC.
Print Assumptions BS.valuation_cases_correct.
Print Assumptions BS.valuation_relation_sound.
Print Assumptions BS.valuation_relation_complete.
Print Assumptions BS.valuation_formula_graph.
Print Assumptions BS.valuation_formula_sound.
Print Assumptions BS.original_valuation_formula_correct.
Print Assumptions BS.valuation_candidate_exists_in_BZC.
Print Assumptions ModelSoundness.original_typing_sound.
