(** Exact internal denotation-family statements. The totality premise is
    deliberately visible; this audit is not whole-model BZC soundness. *)
From PTSrkModel Require Import MaterialDenotationFamily MaterialSelectedGraphs ModelSoundness.
Module MF := MaterialDenotationFamily.MaterialDenotationFamily.
Set Printing Implicit.
Check MF.denotation_valuation_transport.
Check MF.family_denotation.
Check MF.family_equivalent.
Check MF.denotation_family_choice.
Check MF.chosen_family_denotation.
Check MF.chosen_family_inhabited.
Print MF.F.family_formula.
Print MF.parameters.
Print MF.familyF.
Print MF.totalF.
Print MF.chosenF.
Print MF.G.relation_totalF.
Print MF.SG.chosenF.
Check MaterialSelectedGraphs.MaterialSelectedGraphs.bounded_formula_choice.
Check ModelSoundness.original_typing_sound.
Unset Printing Implicit.
Print Assumptions MF.denotation_valuation_transport.
Print Assumptions MF.family_denotation.
Print Assumptions MF.family_equivalent.
Print Assumptions MF.denotation_family_choice.
Print Assumptions MF.chosen_family_denotation.
Print Assumptions MF.chosen_family_inhabited.
Print Assumptions MaterialSelectedGraphs.MaterialSelectedGraphs.bounded_formula_choice.
Print Assumptions ModelSoundness.original_typing_sound.
