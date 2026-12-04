(** Actual material deductions. Formula premises remain explicit; these
    constructor laws do not establish whole-model internal soundness. *)
From PTSrkModel Require Import MaterialNodes MaterialSemanticValidity
  MaterialValidityConstructors MaterialSelectedGraphs ModelSoundness.
Module MN := MaterialNodes.MaterialNodes.
Module MV := MaterialSemanticValidity.MaterialSemanticValidity.
Module VC := MaterialValidityConstructors.MaterialValidityConstructors.
Set Printing Implicit.
Check MN.node_injective.
Check MN.node_from_pairs.
Check MN.node_exists.
Check MV.scopes_transport.
Check MV.step_fields.
Check MV.step_scopes.
Check MV.validity_fields.
Check MV.validity_scopes.
Check MV.original_validity_fields.
Check MV.original_validity_scopes.
Check VC.step_empty.
Check VC.validity_empty.
Check VC.step_extension.
Check VC.validity_extension.
Print MV.fieldsF.
Print VC.emptyFieldsF.
Print VC.extraBoundsF.
Print VC.extensionDataF.
Check MaterialSelectedGraphs.MaterialSelectedGraphs.bounded_formula_choice.
Check ModelSoundness.original_typing_sound.
Unset Printing Implicit.
Print Assumptions MN.node_injective.
Print Assumptions MN.node_from_pairs.
Print Assumptions MN.node_exists.
Print Assumptions MV.scopes_transport.
Print Assumptions MV.step_fields.
Print Assumptions MV.step_scopes.
Print Assumptions MV.validity_fields.
Print Assumptions MV.validity_scopes.
Print Assumptions MV.original_validity_fields.
Print Assumptions MV.original_validity_scopes.
Print Assumptions VC.step_empty.
Print Assumptions VC.validity_empty.
Print Assumptions VC.step_extension.
Print Assumptions VC.validity_extension.
Print Assumptions MaterialSelectedGraphs.MaterialSelectedGraphs.bounded_formula_choice.
Print Assumptions ModelSoundness.original_typing_sound.
