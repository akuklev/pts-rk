(** Store the actual dependent read in the original offset source. Use
    its literal syntax and normalization tables for both row fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticFusedScopedRaw
 ArithmeticUniformReadbackRecovery ArithmeticReadbackRecoveryBounds ArithmeticFusedPaidReadReturn ArithmeticFusedZeroBinderPrice ArithmeticCapturedBinderRows
 ArithmeticSelectedDeclarationTransport ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticProjectedBinderBudget ArithmeticTypedSourcePackets.
Module ArithmeticFusedResidentRow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation width:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Opaque iterate.
Lemma space G F v (mf:derives G(alloc F(iterate 2471 v))):derives G(Le(iterate 2516 v)(width F)).
Proof.
 eapply transitive;[apply(height_monotone 2516 (390+2471));lia|];rewrite iterate_add;exact(and_left _ _ _ (and_right _ _ _ mf)).
Qed.
Theorem store G M F v n k u t x h z (mm:derives G(conditions M))(mf:derives G(alloc F(iterate 2471 v)))
 (su:sc G n u)(st:sc G(Succ n)t)(cut:derives G(Le k n))
 (nn:derives G(Le n(iterate 1150 v)))(uu:derives G(Le u(iterate 1150 v)))(tt0:derives G(Le t(iterate 1150 v)))
 (db:derives G(Le h(iterate 2352 v)))(zb:derives G(Le z(iterate 2352 v)))(rd:derives G(row M n k u t x h z)):
 derives G(row(src F)n k u t x h z).
Proof.
 pose(room:=space G F v mf). pose(setup:=and_left _ _ _ mf).
 pose(mr:=ArithmeticTypingOffsetSetup.source_original G F setup). pose(mn:=ArithmeticTypingOffsetSetup.source_auxiliary G F setup).
 pose(sx:=and_left _ _ _ rd). pose(b:=iterate 1150 v). pose(w:=iterate 2352 v).
 pose(xb:=ArithmeticFusedScopedRaw.bound G b n k u t x(syntax_bound M)(syntax_table M)(original_model G M mm)sx su st cut nn uu tt0).
 assert(rb:derives G(Le(iterate 153 b)(width F))).
 {unfold b;rewrite <-iterate_add;eapply transitive;[apply(height_monotone (153+1150)2516);lia|exact room]. }
 apply and_intro;[exact(ArithmeticFusedScopedRaw.copy G b n k u t x _ _ _ _ (original_model G M mm)sx su st cut nn uu tt0 mr rb)|].
 assert(cap:derives G(Le(iterate 164 w)(width F)))by(unfold w;rewrite <-iterate_add;exact room).
 eapply(ArithmeticUniformReadbackRecovery.recover G _ _ _ _ w h _ _ _ _ true n x h z (original_model _ _ mm)(normal_model _ _ mm)mr mn).
 - eapply transitive;[eapply(ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticReadbackRecoveryBounds.destination_subst eq_refl);[apply reflexive|exact db]|].
   eapply transitive;[apply height_monotone;exact ArithmeticFusedPaidReadReturn.original_height|exact cap].
 - eapply transitive;[eapply(ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticReadbackRecoveryBounds.normal_subst eq_refl);[apply reflexive|exact db]|].
   eapply transitive;[apply height_monotone;exact ArithmeticFusedPaidReadReturn.normal_height|exact cap].
 - exact(and_right _ _ _ rd).
 - eapply transitive;[exact nn|apply height_monotone;lia].
 - eapply transitive;[exact xb|unfold b,w;rewrite <-iterate_add;apply height_monotone;lia].
 - apply reflexive.
 - exact zb.
Qed.
End ArithmeticFusedResidentRow.
Print Assumptions ArithmeticFusedResidentRow.store.
