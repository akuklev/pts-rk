(** Actual internal material BZC graph and application deductions.
    Original whole-model soundness still retains its native parameters. *)
From PTSrkModel Require Import MaterialGraphs MaterialApplication
  MaterialBoundedSelection ModelSoundness.
Module MG := MaterialGraphs.MaterialGraphs.
Module MA := MaterialApplication.MaterialApplication.
Module MS := MaterialBoundedSelection.MaterialBoundedSelection.
Set Printing Implicit.
Check @MG.graph_predicate_embeds.
Check MG.separated_graph_exists.
Check MG.separated_graph_correct.
Check MG.graph_exists.
Check MG.graph_application.
Check MG.graph_no_junk.
Check MG.graph_total.
Check MG.graph_unique.
Check MG.graph_function_laws.
Check MG.functional_graph_exists.
Check MA.value_unique_apply.
Check MA.apply_value_cover.
Check MA.apply_value_contains.
Check MA.application_value.
Check MA.graph_point_unique.
Check MA.graph_application_value.
Check MS.bounded_selection_laws.
Check ModelSoundness.original_typing_sound.
Unset Printing Implicit.
Print Assumptions MG.graph_predicate_embeds.
Print Assumptions MG.separated_graph_exists.
Print Assumptions MG.separated_graph_correct.
Print Assumptions MG.graph_exists.
Print Assumptions MG.graph_application.
Print Assumptions MG.graph_no_junk.
Print Assumptions MG.graph_total.
Print Assumptions MG.graph_unique.
Print Assumptions MG.graph_function_laws.
Print Assumptions MG.functional_graph_exists.
Print Assumptions MA.value_unique_apply.
Print Assumptions MA.apply_value_cover.
Print Assumptions MA.apply_value_contains.
Print Assumptions MA.application_value.
Print Assumptions MA.graph_point_unique.
Print Assumptions MA.graph_application_value.
Print Assumptions MS.bounded_selection_laws.
Print Assumptions ModelSoundness.original_typing_sound.
