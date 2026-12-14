(** An arbitrary registered offset prefix at the same binder depth
    fixes both the term and its mark. A changing offset prefix must
    therefore strictly increase the depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticMaximumFunctionality ArithmeticFactTransport ArithmeticOffsetShiftProgram ArithmeticInterchangeCarrier
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftZero ArithmeticDevelopedNormalSupply ArithmeticDevelopedNormalObserver ArithmeticFusedOccurrenceCopyOffsetEdge
 ArithmeticRankedOccurrenceInduction ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedQueryPath ArithmeticSourceModelWitnesses
 ArithmeticProjectedRawInput ArithmeticFusedOccurrenceCopyTree ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedUnchangedDepth.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation edge:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge. Local Abbreviation size:=ArithmeticFusedOccurrenceCopyOffsetEdge.size.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Lemma identity G p k d t u (eq:derives G(Eq d Zero))(op:derives G(edge p k d t u)):derives G(Eq u t).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R Z Y U T m bank.
 pose(P:=rr f p);pose(W:=size P);pose proof(m _ op)as ed;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren in ed.
 pose(mr:=ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ bank);pose(mo:=ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ bank).
 pose(raw:=ArithmeticFusedOccurrenceCopyOffsetEdge.read J P _ _ _ _ Y U(ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ bank)
 (ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ bank)mr mo ed).
 pose(C:=ArithmeticInterchangeCarrier.limit W).
 eapply(ArithmeticProjectedRawInput.fresh J C);intros K g S more ms.
 pose(F:=ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters(rn g W)(rn g C)(rn g Y)(rn g U)S).
 eapply(ArithmeticOffsetShiftZero.zero_identity K F(rn g(rn f k))).
 - apply and_intro;[pose proof(more _ mr)as h;rewrite ArithmeticCheckerFacts.model_rename in h;exact h|apply and_intro;[pose proof(more _ mo)as h;rewrite ArithmeticOffsetShiftProgram.model_rename in h;exact h|apply and_intro;[exact ms|]]].
   change (derives K(Le(ArithmeticInterchangeCarrier.limit(rn g W))(rn g(ArithmeticInterchangeCarrier.limit W))));rewrite ArithmeticInterchangeCarrier.limit_rename;apply reflexive.
 - pose proof(more _ raw)as v;rewrite ArithmeticOffsetShiftProgram.fact_rename in v.
   pose(z:=more _ (m _ eq));unfold ArithmeticOffsetShiftCoherenceSetup.renamed,ArithmeticOffsetShiftProgram.fact.
   eapply ArithmeticFactTransport.transport;[|exact v];repeat first[split|apply eq_reflexivity|exact z|exact tt].
Qed.
Definition invariant (_:nat->term)(_ n t _:term) n0 t0:=And(Le n0 n)(Imp(Eq n n0)(Eq t t0)).
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive invariant
 (fun _ _ _ _ _ _ _=>bounded_and _ _ (bounded_le _ _)(bounded_imp _ _ (bounded_eq _ _)(bounded_eq _ _)))
 (fun _ _ _ _ _ _ _ _ _=>eq_refl)(fun _ _ _ _ _ _ _ _=>eq_refl)(fun _ _ _ _ _ _ _ _=>eq_refl).
Theorem along G p n t l m u a (b:bounds G p n t l)(c:bounds G p m u a)
 (route:derives G(ArithmeticDevelopedOffsetPrefix.path p(key n t l)(key m u a))):
 derives G(And(Le n m)(Imp(Eq m n)(And(Eq u t)(Eq a l)))).
Proof.
 assert(r:derives G(invariant p Zero m u a n t)).
 { eapply(ArithmeticDevelopedOffsetInduction.along G motive p n t n t l m u a b c route).
 - apply and_intro;[apply reflexive|apply imp_intro,eq_reflexivity].
 - intros J f ext K g s more fit shift old.
   pose(P:=rr g(rr f p));pose(N:=rn g(rn f n));pose(T:=rn g(rn f t)).
   pose(next:=and_left _ _ _ shift).
   assert(inc:derives K(Le(s 0)(s 3)))by(eapply right_equality;[apply symmetry;exact next|apply ArithmeticAdditionCancellation.extend_right]).
   apply and_intro;[exact(transitive _ _ _ _ (and_left _ _ _ old)inc)|apply imp_intro].
   match goal with |-derives (?F::?H) _=>pose(L:=F::H);pose(stop:=here H F)end.
   assert(cur:derives L(Eq(s 0)N))by(apply ArithmeticMaximumFunctionality.antisymmetric;[eapply right_equality;[exact stop|apply under;exact inc]|apply under;exact(and_left _ _ _ old)]).
   assert(z:derives L(Eq(s 6)Zero)).
   { apply(ArithmeticAdditionCancellation.cancel_left L _ _ (s 0));eapply transitivity;[apply symmetry,under;exact next|].
     eapply transitivity;[exact stop|];eapply transitivity;[apply symmetry;exact cur|apply symmetry,arithmetic,addition_zero]. }
   eapply transitivity;[eapply(identity L P(s 5)(s 6)(s 1)(s 4)z);apply under;exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ shift)))|].
   eapply imp_elim;[apply under;exact(and_right _ _ _ old)|exact cur]. }
 apply and_intro;[exact(and_left _ _ _ r)|apply imp_intro,and_intro;[eapply imp_elim;[apply under;exact(and_right _ _ _ r)|apply here]|apply under;exact(ArithmeticDevelopedOffsetInduction.same_label G p n t l m u a b c route)]].
Qed.
End ArithmeticDevelopedUnchangedDepth.
Print Assumptions ArithmeticDevelopedUnchangedDepth.along.
