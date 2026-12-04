(** Internal extraction from the literal original typing formula. Semantic
    and hierarchy-bound premises of validity extension remain explicit. *)
From PTSrkModel Require Import MaterialTypingScopes ModelSoundness.
Module TS := MaterialTypingScopes.MaterialTypingScopes.
Set Printing Implicit.
Check TS.quad_injective.
Check TS.typing_node_injective.
Check TS.typing_step_scopes.
Check TS.typing_scopes.
Check TS.original_typing_scopes.
Check TS.typed_declaration_scope.
Check TS.validity_extension_typed.
Print TS.typingF.
Print TS.typingCertificateF.
Print TS.typingScopesF.
Print TS.scopeAtomF.
Print MaterialContextScoping.MaterialContextScoping.childBoundsF.
Print MaterialContextScoping.MaterialContextScoping.scopePairBoundsF.
Print MaterialValidityConstructors.MaterialValidityConstructors.extraBoundsF.
Print MaterialValidityConstructors.MaterialValidityConstructors.extensionDataF.
Unset Printing Implicit.
Print Assumptions TS.quad_injective.
Print Assumptions TS.typing_node_injective.
Print Assumptions TS.typing_step_scopes.
Print Assumptions TS.typing_scopes.
Print Assumptions TS.original_typing_scopes.
Print Assumptions TS.typed_declaration_scope.
Print Assumptions TS.validity_extension_typed.
Print Assumptions ModelSoundness.original_typing_sound.
