(** These selection theorems construct the independent material calculus's
    derives BZC proofs. Original model soundness remains a distinct native
    theorem with its explicit supplied-model parameters. *)
From PTSrkModel Require Import MaterialLogic MaterialBoundedSelection ModelSoundness.
Module ML := MaterialLogic.MaterialLogic.
Module MS := MaterialBoundedSelection.MaterialBoundedSelection.
Set Printing Implicit.
Check ML.rename_comp.
Check ML.embed_rename.
Check ML.weakening.
Check ML.equality_symmetric.
Check MS.nonempty_subsets_have_choice.
Check MS.nonempty_subsets_exist.
Check MS.bounded_subset_selector_exists.
Check MS.fiber_extensionality.
Check MS.bounded_fiber_exists.
Check MS.selected_value.
Check MS.selected_unique.
Check MS.selected_total.
Check MS.bounded_fiber_equivalent.
Check MS.bounded_selected_equivalent.
Check MS.bounded_selected_total.
Check MS.bounded_selected_value.
Check MS.bounded_selected_unique.
Check MS.bounded_selection_laws.
Check MS.bounded_selected_subset_exists.
Check ModelSoundness.original_typing_sound.
Unset Printing Implicit.
Print Assumptions ML.rename_comp.
Print Assumptions ML.embed_rename.
Print Assumptions ML.weakening.
Print Assumptions ML.equality_symmetric.
Print Assumptions MS.nonempty_subsets_have_choice.
Print Assumptions MS.nonempty_subsets_exist.
Print Assumptions MS.bounded_subset_selector_exists.
Print Assumptions MS.fiber_extensionality.
Print Assumptions MS.bounded_fiber_exists.
Print Assumptions MS.selected_value.
Print Assumptions MS.selected_unique.
Print Assumptions MS.selected_total.
Print Assumptions MS.bounded_fiber_equivalent.
Print Assumptions MS.bounded_selected_equivalent.
Print Assumptions MS.bounded_selected_total.
Print Assumptions MS.bounded_selected_value.
Print Assumptions MS.bounded_selected_unique.
Print Assumptions MS.bounded_selection_laws.
Print Assumptions MS.bounded_selected_subset_exists.
Print Assumptions ModelSoundness.original_typing_sound.
