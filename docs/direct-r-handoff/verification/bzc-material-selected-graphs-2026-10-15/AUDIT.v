(** Fresh public types and transitive assumptions. The material choice
    deduction is distinct from native parameterized whole-model soundness. *)
From PTSrkModel Require Import MaterialValueBounds MaterialSelectionValue
  MaterialSelectedGraphs MaterialBoundedSelection ModelSoundness.
Module VB := MaterialValueBounds.MaterialValueBounds.
Module SV := MaterialSelectionValue.MaterialSelectionValue.
Module SG := MaterialSelectedGraphs.MaterialSelectedGraphs.
Module MS := MaterialBoundedSelection.MaterialBoundedSelection.
Set Printing Implicit.
Check VB.ordered_pair_value_bound.
Check VB.application_value_bound.
Check VB.value_bound_exists.
Check VB.bounded_application_value.
Check SV.choice_point_unique.
Check SV.choice_apply_value.
Check SV.value_selected_equivalent.
Check SG.bounded_value_selected_equivalent.
Check SG.certificate_selected.
Check SG.certificate_inhabited.
Check SG.certificate_total.
Check SG.certificate_unique.
Check SG.selected_function_exists.
Check SG.selected_graph_value.
Check SG.selected_graph_laws.
Check SG.selected_choice_exists.
Check SG.bounded_formula_choice.
Print SG.chosenF.
Print SG.selectorF.
Check MS.bounded_selection_laws.
Check ModelSoundness.original_typing_sound.
Unset Printing Implicit.
Print Assumptions VB.ordered_pair_value_bound.
Print Assumptions VB.application_value_bound.
Print Assumptions VB.value_bound_exists.
Print Assumptions VB.bounded_application_value.
Print Assumptions SV.choice_point_unique.
Print Assumptions SV.choice_apply_value.
Print Assumptions SV.value_selected_equivalent.
Print Assumptions SG.bounded_value_selected_equivalent.
Print Assumptions SG.certificate_selected.
Print Assumptions SG.certificate_inhabited.
Print Assumptions SG.certificate_total.
Print Assumptions SG.certificate_unique.
Print Assumptions SG.selected_function_exists.
Print Assumptions SG.selected_graph_value.
Print Assumptions SG.selected_graph_laws.
Print Assumptions SG.selected_choice_exists.
Print Assumptions SG.bounded_formula_choice.
Print Assumptions MS.bounded_selection_laws.
Print Assumptions ModelSoundness.original_typing_sound.
