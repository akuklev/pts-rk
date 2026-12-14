From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticEquality ArithmeticRawSubstitutionModelSyntax ArithmeticScopePolynomialRecovery
 ArithmeticScopeCarrier ArithmeticExistingRawSubstitution ArithmeticModelCarrier ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions.
From ManuscriptErasureSubstitute Require RawAnswer.
From SourceInduction Require OriginalPackets.
From Pi1Limits Require Export FixedDegreeAdmit.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap:=FixedDegreeAdmitCancel.room.
Definition chosen W R V u B:=BEx V(fact(shift_term R)(Succ(shift_term W))Substitute[Zero;shift_term u;shift_term B;Var 0]).
Lemma chosen_ren W R V u B f:rename_formula f(chosen W R V u B)=chosen(rn f W)(rn f R)(rn f V)(rn f u)(rn f B).
Proof. unfold chosen,BEx;cbn [rename_formula];rewrite fact_rename;cbn [map rename_term];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G W R V u B y(h:derives G(Le y V))(row:derives G(fact R(Succ W)Substitute[Zero;u;B;y])):
 derives G(chosen W R V u B).
Proof. apply(ex_intro _ _ y);unfold inst;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term replace_zero];
 rewrite !ArithmeticEquality.instantiate_shift_term;apply and_intro;assumption. Qed.
Lemma cap_ren V f:rn f(cap V)=cap(rn f V).
Proof. unfold cap;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename,donor_ren;reflexivity. Qed.
Local Opaque ArithmeticRawSubstitutionModelSyntax.target FixedDegreeAdmitCancel.donor.
Lemma from_scopes G W R V u B (M:derives G(model W R(Succ W)))(fee:derives G(Le(cap V)W))
 (fu:derives G(Le u V))(fb:derives G(Le B V))(su:derives G(fact R(Succ W)Scope[Zero;u]))
 (sb:derives G(fact R(Succ W)Scope[Succ Zero;B])):derives G(chosen W R(cap V)u B).
Proof.
 apply(OriginalPackets.at_model G(cap V));intros J f T mv _ compact;rewrite cap_ren in compact;rewrite chosen_ren,cap_ren.
 pose proof(mv _ M)as big;rewrite model_rename in big.
 pose proof(mv _ fee)as paid;cbn [rename_formula]in paid;rewrite cap_ren in paid.
 pose proof(mv _ su)as us;pose proof(mv _ sb)as bs;rewrite fact_rename in us,bs.
 apply(OriginalPackets.at_model J(FixedDegreeAdmitCancel.donor(rn f V)));intros K g S mv2 _ small;rewrite donor_ren in small.
 pose proof(mv2 _ compact)as comp;rewrite model_rename in comp;cbn [rename_term] in comp;rewrite !cap_ren in comp.
 pose proof(mv2 _ big)as wide;rewrite model_rename in wide.
 pose proof(mv2 _ us)as U;pose proof(mv2 _ bs)as B0;rewrite fact_rename in U,B0.
 pose proof(mv2 _ paid)as room;cbn [rename_formula] in room;rewrite cap_ren in room.
 set(v:=rn g(rn f V))in *.
 pose(uu:=ArithmeticScopePolynomialRecovery.from_fields _ _ _ _ _ (Succ v) _ _ wide small(reflexive _ _) U(zero _ _)
 (successor_right _ _ _ (mv2 _ (mv _ fu)))).
 pose(bb:=ArithmeticScopePolynomialRecovery.from_fields _ _ _ _ _ (Succ v) _ _ wide small(reflexive _ _) B0
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _(zero _ _))(successor_right _ _ _ (mv2 _ (mv _ fb)))).
 pose(cut:=ArithmeticExistingRawSubstitution.construct K (FixedDegreeAdmitCancel.donor v) S (cap v)(rn g T) Zero Zero (rn g(rn f u))(rn g(rn f B)) small comp(reflexive K(cap v))uu bb(reflexive K Zero)).
 rewrite chosen_ren,cap_ren.
 eapply(RawAnswer.with_output _ _ _ _ _ _ _ cut);intros H h y mv3 yb cuty.
 pose proof(mv3 _ comp)as a;rewrite model_rename in a.
 pose proof(mv3 _ wide)as b;rewrite model_rename in b.
 rewrite chosen_ren;apply(put _ _ _ _ _ _ y yb).
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv3 _ room)a b cuty).
Qed.
Print Assumptions from_scopes.
