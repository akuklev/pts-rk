(** At a root-depth firing the incoming argument is exactly the original
    caller argument with the captured term substituted at its original
    index. Both the raw substitution and the copied label are retained. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticMaximumFunctionality ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticFusedCompactVariableOrigin ArithmeticFusedZeroHead ArithmeticSelectedStampWitness ArithmeticFusedSelectedIndexedPosition
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftZero ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedQuerySource
 ArithmeticFusedOccurrenceCopyTree ArithmeticOccurrenceCopyDescent ArithmeticDevelopedUnchangedDepth
 ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticFusedSelectedIndexedQuery.
Module ArithmeticDevelopedRootOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation copy:=ArithmeticOccurrenceCopyDescent.move.
Definition input X(w:nat->term)E x A l v b:=And(typed(obs X)(w 0)E x A)(copy(box w)(w 4)(w 5)(w 6)x l v b).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Lemma at_copy G X P w p s x A l ux br m v b(off:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))
 (loc:derives G(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(root:derives G(Eq m(w 3)))
 (source:derives G(typed(obs X)(s 0)(s 1)x A))(copied:derives G(copy(box w)(s 3)(s 5)(w 6)x l ux br))
 (src:bounds G p(s 4)ux br)(dst:bounds G p m v b)(track:derives G(path p(key(s 4)ux br)(key m v b))):
 derives G(And(Eq(s 0)(w 0))(And(Eq(s 3)(w 4))(input X w(s 1)x A l v b))).
Proof.
 pose(state:=and_right _ _ _ loc);pose(tail0:=and_right _ _ _ state);pose(depth:=and_left _ _ _ tail0).
 pose(tr:=ArithmeticDevelopedUnchangedDepth.along G p(s 4)ux br m v b src dst track).
 assert(low:derives G(Le(w 3)(s 4)))by(eapply right_equality;[apply symmetry;exact depth|apply ArithmeticAdditionCancellation.extend_right]).
 assert(same:derives G(Eq m(s 4)))by(apply ArithmeticMaximumFunctionality.antisymmetric;[eapply left_equality;[apply symmetry;exact root|exact low]|exact(and_left _ _ _ tr)]).
 pose(id0:=imp_elim _ _ _ (and_right _ _ _ tr)same).
 assert(z:derives G(Eq(s 2)Zero)).
 { eapply(ArithmeticAdditionCancellation.cancel_left G(s 2)Zero(w 3));eapply transitivity;[apply symmetry;exact depth|].
   eapply transitivity;[apply symmetry;exact same|eapply transitivity;[exact root|apply symmetry,arithmetic,addition_zero]]. }
 assert(drop:forall k,derives G(Eq(Add k(s 2))k)).
 { intro k;eapply transitivity;[apply addition;[apply eq_reflexivity|exact z]|apply arithmetic,addition_zero]. }
 pose(n0:=transitivity _ _ _ _ (and_left _ _ _ state)(drop(w 0)));pose(c0:=transitivity _ _ _ _ (and_left _ _ _ loc)(drop(w 4))).
 pose(Q:=ArithmeticOffsetSubstitutionSetup.coherence P).
 assert(shift:derives G(ArithmeticOffsetShiftCoherenceSetup.renamed Q Zero Zero(w 5)(s 5))).
 { unfold ArithmeticOffsetShiftCoherenceSetup.renamed;eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ tail0))];eqs. }
 pose(t0:=ArithmeticOffsetShiftZero.zero_identity G Q Zero(w 5)(s 5)(ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ off)shift).
 pose(v0:=symmetry _ _ _ (and_left _ _ _ id0));pose(b0:=symmetry _ _ _ (and_right _ _ _ id0)).
 pose(type0:=and_left _ _ _ source);pose(nf:=and_right _ _ _ source).
 apply and_intro;[exact n0|apply and_intro;[exact c0|]].
 apply and_intro;apply and_intro;eapply ArithmeticFactTransport.transport;
 [|exact type0| |exact nf| |exact(and_left _ _ _ copied)| |exact(and_right _ _ _ copied)];eqs.
Qed.
Theorem with_address G X P w p s fn x C o ux br m v b(check:derives G(conditions(obs X)))(off:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))
 (loc:derives G(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(root:derives G(Eq m(w 3)))
 (original:derives G(orig X(s 0)(s 1)fn x C o))(copied:derives G(copy(box w)(s 3)(s 5)(w 6)x(o 12)ux br))
 (src:bounds G p(s 4)ux br)(dst:bounds G p m v b)(track:derives G(path p(key(s 4)ux br)(key m v b))):
 derives G(And(Eq(s 0)(w 0))(And(Eq(s 3)(w 4))(input X w(s 1)x(o 0)(o 12)v b))).
Proof.
 pose(head:=and_left _ _ _ original);pose(nf:=ArithmeticFusedZeroHead.second G(obs X)ArithmeticBinaryConstructors.AppNode(s 0)fn x check(and_left _ _ _ head)).
 pose(type0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ head)))).
 exact(at_copy G X P w p s x(o 0)(o 12)ux br m v b off loc root(and_intro _ _ _ type0 nf)copied src dst track).
Qed.
Theorem at_entry G X Z P w p (s:nat->term) x A l ux br g h m v b
 (off:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))(root:derives G(Eq m(w 3)))
 (child:derives G(ArithmeticFusedSelectedIndexedQuery.contents X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)x l ux br A g h))
 (src:bounds G p(s 4)ux br)(dst:bounds G p m v b)(track:derives G(path p(key(s 4)ux br)(key m v b))):
 derives G(And(Eq(s 0)(w 0))(And(Eq(s 3)(w 4))(input X w(s 1)x A l v b))).
Proof.
 pose(loc:=and_right _ _ _ (and_left _ _ _ child));pose(source:=and_right _ _ _ (and_right _ _ _ child)).
 exact(at_copy G X P w p s x A l ux br m v b off(and_left _ _ _ loc)root
   (and_intro _ _ _ (and_left _ _ _ source)(and_left _ _ _ (and_right _ _ _ source)))
   (and_right _ _ _ (and_right _ _ _ loc))src dst track).
Qed.
Theorem at_prefix G X P w p s fn x C o ux br m v b(check:derives G(conditions(obs X)))(off:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))
 (loc:derives G(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(root:derives G(Eq m(w 3)))
 (original:derives G(orig X(s 0)(s 1)fn x C o))(copied:derives G(copy(box w)(s 3)(s 5)(w 6)x(o 12)ux br))
 (src:bounds G p(s 4)ux br)(dst:bounds G p m v b)(track:derives G(path p(key(s 4)ux br)(key m v b))):
 derives G(input X w(s 1)x(o 0)(o 12)v b).
Proof.
 exact(and_right _ _ _ (and_right _ _ _ (with_address G X P w p s fn x C o ux br m v b check off loc root original copied src dst track))).
Qed.
End ArithmeticDevelopedRootOperand.
Print Assumptions ArithmeticDevelopedRootOperand.at_prefix.
Print Assumptions ArithmeticDevelopedRootOperand.at_entry.
