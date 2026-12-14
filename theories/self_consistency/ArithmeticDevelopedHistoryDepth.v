(** Complete passes leave the surrounding depth fixed and offsets can
    only increase it. The conclusion applies to arbitrary registered
    histories, including the suffix after the first physical firing. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticRankedOccurrenceInduction ArithmeticDevelopedPathInvariant
 ArithmeticDevelopedQueryPath ArithmeticFusedOccurrenceCopyTree.
Module ArithmeticDevelopedHistoryDepth.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds.
Definition order (_:nat->term)(_ n _ _:term) start (_:term):=Le start n.
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive order
 (fun _ _ _ _ _ _ _=>bounded_le _ _)(fun _ _ _ _ _ _ _ _ _=>eq_refl)(fun _ _ _ _ _ _ _ _=>eq_refl)(fun _ _ _ _ _ _ _ _=>eq_refl).
Theorem along G p n t l m u a(src:bounds G p n t l)(dst:bounds G p m u a)
 (route:derives G(ArithmeticDevelopedQueryPath.path p(key n t l)(key m u a))):derives G(Le n m).
Proof.
 eapply(ArithmeticDevelopedPathInvariant.along G motive p n Zero n t l m u a src dst route);[apply reflexive|].
 intros J f more K g s bit later fit step prior;destruct bit;[|exact prior].
 eapply transitive;[exact prior|eapply right_equality;[apply symmetry;exact(and_left _ _ _ step)|apply ArithmeticAdditionCancellation.extend_right]].
Qed.
End ArithmeticDevelopedHistoryDepth.
Print Assumptions ArithmeticDevelopedHistoryDepth.along.
