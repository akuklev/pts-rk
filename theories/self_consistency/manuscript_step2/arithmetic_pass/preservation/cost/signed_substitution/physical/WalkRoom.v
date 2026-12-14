(** Prices above a single physical register ceiling. The compact six row
    needs thirty-six levels. A scope address needs twenty-nine. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticScopeCarrier ArithmeticScopeModelRecovery ArithmeticCallEnvelope ArithmeticNaturalTotality
 ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax ArithmeticFiniteSetActions.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSignedSubstitution Require Window.
From ManuscriptPassSignedWalk Require Allocation Frame.
From ManuscriptPassSignedCut Require PaidStep EndpointScopes.
From ManuscriptProbeDepth Require ScopeNodes.
From AgreementIntegration Require AgreementApplicationBudget.
From ManuscriptPhysicalSigned Require Rows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation target:=ArithmeticRawSubstitutionModelSyntax.target.
Definition basis a:=it 65 a. Definition charge a:=it 415 a.
Definition raw_floor a:=it 312 a. Definition six_floor a:=it 713 a. Definition proof_floor a:=it 457 a.
Definition compact a:=it 36 a.
Definition layout a K P B W R V H n u i:=nth i
 [charge a;compact a;K;a;P;W;R;V;H;compact a;basis a;B;n;u] Zero.
Lemma scope_address G a:derives G(Le(ArithmeticScopeCarrier.scope_limit a)(it 29 a)).
Proof.
 pose(q:=ArithmeticNumericEnvelopes.value_envelope G a).
 pose(h:=ArithmeticCallEnvelope.call_bound G(ArithmeticNumericEnvelopes.ambient a) Scope [a;a](ArithmeticNumericEnvelopes.ambient_small G a)(q,(q,tt))).
 eapply transitive;[exact h|].
 pose proof(Window.expression G(Exp(ArithmeticCallEnvelope.level 3(ArithmeticNumericEnvelopes.ambient(Var 0))))(fun _=>a)a 29(fun _=>reflexive _ _)
  ltac:(vm_compute;lia))as d;cbn[subst_term]in d;rewrite ArithmeticCallEnvelope.level_subst,ArithmeticNaturalTotality.ambient_subst in d;exact d.
Qed.
Lemma machine G a:derives G(Le(target(basis a))(it 159 a)).
Proof. pose(b:=basis a).
 pose proof(Window.expression G(target(Var 0))(fun _=>b)b 94(fun _=>reflexive _ _)ltac:(vm_compute;lia))as d;
 rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in d;exact d. Qed.
Lemma proof_price G a key (small:derives G(Le key(charge a))):derives G(Le(PaidStep.cap(charge a)key)(proof_floor a)).
Proof. pose proof(Window.expression G(AgreementApplicationBudget.capacity(Var 0)(Var 1))(fun i=>nth i[charge a;key]Zero)(charge a)42
 ltac:(intros [|[|j]];first[exact small|apply reflexive|destruct j;apply zero])ltac:(vm_compute;lia))as d;rewrite AgreementApplicationBudget.capacity_sub in d;exact d. Qed.
Theorem paid G a K P B W R V H n z
 (src:derives G(TypingProgram.model(compact a)P(Succ a)K))(syntax:derives G(model a P(Succ a)))
 (basis_model:derives G(model(basis a)B(Succ(basis a))))(raw:derives G(model W R(Succ W)))
 (joint:derives G(TypingProgram.model V R(Succ W)H))
 (rw:derives G(Le(raw_floor a)W))(tv:derives G(Le(six_floor a)V)):
 derives G(Allocation.funded(layout a K P B W R V H n z)).
Proof.
 assert(F:derives G(EndpointScopes.resources(Frame.origin(layout a K P B W R V H n z)))).
 { apply and_intro;[apply and_intro;[exact src|apply and_intro;[exact syntax|apply and_intro;[exact basis_model|apply and_intro]]]|].
   - apply(ArithmeticTermTowerBounds.increasing 65).
   - exact(scope_address G(compact a)).
   - eapply transitive;[exact(scope_address G a)|apply ArithmeticTermTowerBounds.height_monotone;lia]. }
 apply and_intro;[exact F|apply and_intro;[exact raw|apply and_intro;[exact joint|apply and_intro]]].
 - eapply transitive;[exact(ArithmeticTermTowerBounds.monotone 153 _ _ _ (machine G a))|exact rw].
 - apply and_intro;[exact(ArithmeticTermTowerBounds.monotone 256 _ _ _ (machine G a))|apply and_intro].
   + eapply transitive;[|exact tv];apply(ArithmeticTermTowerBounds.monotone 256).
     apply proof_price,ArithmeticTermTowerBounds.height_monotone;lia.
   + apply and_intro;[apply reflexive|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.
Lemma recover_scope G W R a P n z (src:derives G(model W R(Succ W)))(dst:derives G(model(basis a)P(Succ(basis a))))
 (sn:derives G(Le n a))(sz:derives G(Le z a))(r:derives G(fact R(Succ W)Scope[n;z])):
 derives G(fact P(Succ(basis a))Scope[n;z]).
Proof.
 refine(ArithmeticScopeModelRecovery.from_fields G W R(basis a)P a n z src dst _ r sn sz).
 set(t:=ArithmeticScopeCarrier.scope_limit a).
 pose proof(Window.expression G(ArithmeticScopeModelRecovery.capacity(Var 0))(fun _=>t)(it 29 a)36
 (fun _=>scope_address G a)ltac:(vm_compute;lia))as d;rewrite ArithmeticScopeModelRecovery.capacity_subst in d;exact d.
Qed.
Print Assumptions paid.
