(** Actual independent material BZC deductions for the original pair and
    Cartesian constructions. Whole-model soundness is still a native theorem. *)
From PTSrkModel Require Import MaterialPairs MaterialCartesian
  MaterialBoundedSelection ModelSoundness.
Module MP := MaterialPairs.MaterialPairs.
Module MC := MaterialCartesian.MaterialCartesian.
Module MS := MaterialBoundedSelection.MaterialBoundedSelection.
Set Printing Implicit.
Check MP.pair_exists.
Check MP.singleton_exists.
Check MP.singleton_injective.
Check MP.components_injective.
Check MP.bounded_pair_equivalent.
Check MP.ordered_pair_intro.
Check MP.ordered_pair_injective.
Check MP.ordered_pair_exists.
Check MP.singleton_unique.
Check MP.empty_unique.
Check MP.pair_unique.
Check MP.components_unique.
Check MP.ordered_pair_unique.
Check MP.ordered_pair_application.
Check MC.union_exists.
Check MC.power_exists.
Check MC.pair_subset.
Check MC.singleton_subset.
Check MC.empty_subset.
Check MC.ordered_pair_bound.
Check MC.pair_bound_apply.
Check MC.pair_bound_exists.
Check MC.cartesian_bound_exists.
Check MC.edge_in_bound.
Check MC.separated_cartesian_exists.
Check MC.separated_cartesian_correct.
Check MC.cartesian_exists.
Check MC.cartesian_application.
Check MS.bounded_selection_laws.
Check ModelSoundness.original_typing_sound.
Unset Printing Implicit.
Print Assumptions MP.pair_exists.
Print Assumptions MP.singleton_exists.
Print Assumptions MP.singleton_injective.
Print Assumptions MP.components_injective.
Print Assumptions MP.bounded_pair_equivalent.
Print Assumptions MP.ordered_pair_intro.
Print Assumptions MP.ordered_pair_injective.
Print Assumptions MP.ordered_pair_exists.
Print Assumptions MP.singleton_unique.
Print Assumptions MP.empty_unique.
Print Assumptions MP.pair_unique.
Print Assumptions MP.components_unique.
Print Assumptions MP.ordered_pair_unique.
Print Assumptions MP.ordered_pair_application.
Print Assumptions MC.union_exists.
Print Assumptions MC.power_exists.
Print Assumptions MC.pair_subset.
Print Assumptions MC.singleton_subset.
Print Assumptions MC.empty_subset.
Print Assumptions MC.ordered_pair_bound.
Print Assumptions MC.pair_bound_apply.
Print Assumptions MC.pair_bound_exists.
Print Assumptions MC.cartesian_bound_exists.
Print Assumptions MC.edge_in_bound.
Print Assumptions MC.separated_cartesian_exists.
Print Assumptions MC.separated_cartesian_correct.
Print Assumptions MC.cartesian_exists.
Print Assumptions MC.cartesian_application.
Print Assumptions MS.bounded_selection_laws.
Print Assumptions ModelSoundness.original_typing_sound.
