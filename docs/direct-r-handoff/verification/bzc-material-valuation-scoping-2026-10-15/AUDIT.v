(** Internal valuation-scope extension; ambient bounds remain explicit. *)
From PTSrkModel Require Import MaterialValuationScoping ModelSoundness.
Module VS := MaterialValuationScoping.MaterialValuationScoping.
Set Printing Implicit.
Check VS.valuation_step_extension.
Check VS.valuation_extension.
Check VS.original_valuation_scope_extension.
Check VS.valid_parent_valuation_scope_extension.
Print VS.boundsF.
Print VS.extensionF.
Print VS.pairMemberF.
Print VS.valuationF.
Print VS.certificateF.
Print VS.model_parameters.
Unset Printing Implicit.
Print Assumptions VS.valuation_step_extension.
Print Assumptions VS.valuation_extension.
Print Assumptions VS.original_valuation_scope_extension.
Print Assumptions VS.valid_parent_valuation_scope_extension.
Print Assumptions ModelSoundness.original_typing_sound.
