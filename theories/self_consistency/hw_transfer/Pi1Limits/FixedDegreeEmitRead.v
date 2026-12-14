From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution
 ArithmeticCallSyntax ArithmeticEquality.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticEquations Require AgreementOriginalInputs.
From Pi1Limits Require Export FixedDegreeEmitNumeral.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=FixedDegreeEmitNode.rows.
(** First open the actual iteration record, then the two selected row fields.
    The second continuation sees both proofs in the same object context. *)
Definition visit G (S0:stock) N b Z (r:derives G(result S0 N b))
 (use:forall J f,mv G J f -> forall K g,mv J K g -> forall T x m q,
 let ee:=mapped(rn g)(mapped(rn f)(parameters S0 N b)) in
 derives K(intact edge T (ee 1)(ee 2)(rn g(rn f N))x ee) ->
 derives K(row (bank ee)(ee 6)x m q(Aterm(dom S0))(numeral 3)) ->
 derives K(extra(bank ee)x) ->
 derives K(rename_formula g(rename_formula f Z))):derives G Z.
Proof.
 eapply(RoundChain.read_state _ _ _ _ _ _ r);intros J f M T x h.
 pose(P:=and_left _ _ _(and_right _ _ _ h)).
 eapply(FixedDegreeEmitSyntax.read _ _ _ _ _ _ (and_right _ _ _(and_right _ _ _ h))).
 intros K g M0 m q data.
 pose(R:=and_right _ _ _(and_right _ _ _(and_right _ _ _ data))).
 eapply(use J f M K g M0 (rn g T)(rn g x)m q);[|exact(and_left _ _ _ R)|exact(and_right _ _ _ R)].
 pose proof(M0 _ P)as p;unfold intact in p;cbn [rename_formula] in p;
 rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,RoundPath.rows_ren in p;exact p.
Defined.
Definition source G S0 N b Z models room := @visit G S0 N b Z (emit S0 G N b models room).
Print Assumptions source.
