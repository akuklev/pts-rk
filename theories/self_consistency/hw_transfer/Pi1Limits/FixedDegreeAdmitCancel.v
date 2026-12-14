(** Write an actual cancelling Substitute in the receiving bank. Its price
    depends on the three data fields, independently of the receiving width. *)
From PTSrk.SelfConsistency Require Import ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier
 ArithmeticSuccessorDeductions ArithmeticScopeWeakening ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax
 ArithmeticShiftCancellation ArithmeticCallArguments ArithmeticCallSyntax ArithmeticSourceModelWitnesses.
From SourceInduction Require OriginalPackets.
From ManuscriptErasureSubstitute Require RawAnswer.
From Pi1Limits Require Export FixedDegreeEmitElementary.
Local Abbreviation rn := rename_term.
Local Abbreviation scope := ArithmeticScopeCarrier.scope_limit.
Local Abbreviation capacity := ArithmeticScopePolynomialRecovery.capacity.
Local Abbreviation raw W R := (model W R(Succ W)).
Local Abbreviation row W R := (fact R(Succ W)).
Definition donor V := capacity(scope(Succ V)).
Definition room V := ArithmeticRawSubstitutionModelSyntax.target(donor V).
Lemma donor_ren V f : rn f(donor V)=donor(rn f V).
Proof. unfold donor;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Theorem write G W R V u A B (M:derives G(raw W R))
 (fee:derives G(Le(room V) W))(uf:derives G(Le u V))(bf:derives G(Le B V))
 (us:derives G(row W R Scope[Zero;u]))(bs:derives G(row W R Scope[Succ Zero;B]))
 (lift:derives G(row W R Shift[Zero;A;B])) : derives G(row W R Substitute[Zero;u;B;A]).
Proof.
 apply(OriginalPackets.at_model G(donor V));intros J f S mv _ small;rewrite donor_ren in small.
 pose proof(mv _ M)as big;rewrite model_rename in big.
 pose proof(mv _ fee)as paid;cbn [rename_formula]in paid;unfold room in paid;
 rewrite ArithmeticRawSubstitutionModelSyntax.target_rename,donor_ren in paid.
 pose proof(mv _ us)as U;pose proof(mv _ bs)as T;rewrite fact_rename in U,T.
 pose proof(mv _ lift)as L;rewrite fact_rename in L.
 pose proof(ArithmeticScopePolynomialRecovery.from_fields _ _ _ _ _ (Succ(rn f V)) _ _ big small (reflexive _ _) U
 (zero _ _) (successor_right _ _ _ (mv _ uf)))as scoped_u.
 pose proof(ArithmeticScopePolynomialRecovery.from_fields _ _ _ _ _ (Succ(rn f V)) _ _ big small (reflexive _ _) T
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _)) (successor_right _ _ _ (mv _ bf)))as scoped_b.
 pose(cut:=ArithmeticExistingRawSubstitution.construct _ _ _ _ _ _ _ _ _ small big paid scoped_u scoped_b (reflexive _ _)).
 eapply(RawAnswer.with_output _ _ _ _ _ _ _ cut);intros K g v go _ chosen.
 pose proof(go _ big)as obs;pose proof(go _ L)as keep;rewrite model_rename in obs;rewrite fact_rename in keep.
 pose proof(ArithmeticShiftCancellation.cancel _ _ _ _ _ _ _ _ obs keep chosen)as eq.
 rewrite !fact_rename;cbn [map rename_term];eapply ArithmeticCallArguments.four_equal;
 [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eq|exact chosen].
Qed.
Print Assumptions write.
