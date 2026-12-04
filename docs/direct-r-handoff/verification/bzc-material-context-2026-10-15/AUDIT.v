(** Actual original context-scope and validity constructors. Remaining
    declaration-scoping, semantic and hierarchy-bound premises are visible. *)
From PTSrkModel Require Import MaterialContextScoping ModelSoundness.
Module CS := MaterialContextScoping.MaterialContextScoping.
Set Printing Implicit.
Check CS.context_step_extension.
Check CS.context_extension.
Check CS.original_context_scope_extension.
Check CS.valid_parent_context_scope_extension.
Check CS.extension_fields.
Check CS.validity_extension_scoped.
Print CS.contextF.
Print CS.termF.
Print CS.certificateF.
Print CS.childBoundsF.
Print CS.scopePairBoundsF.
Print MaterialValidityConstructors.MaterialValidityConstructors.extensionDataF.
Print MaterialValidityConstructors.MaterialValidityConstructors.extraBoundsF.
Unset Printing Implicit.
Print Assumptions CS.context_step_extension.
Print Assumptions CS.context_extension.
Print Assumptions CS.original_context_scope_extension.
Print Assumptions CS.valid_parent_context_scope_extension.
Print Assumptions CS.extension_fields.
Print Assumptions CS.validity_extension_scoped.
Print Assumptions ModelSoundness.original_typing_sound.
