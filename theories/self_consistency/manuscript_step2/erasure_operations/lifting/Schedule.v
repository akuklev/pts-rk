(** Four fixed widths over a common bound z on the incoming raw and six
    carriers. The optional large comparison table remains below stage 1472. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticScopeCarrier ArithmeticOffsetShiftEnvelopes
 ArithmeticInterchangeCarrier ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram ArithmeticCallSyntax ArithmeticFiniteSetActions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticEquality.
From ManuscriptArithmeticEquations Require AgreementScope.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptProbeDepth Require DomainScope.
From ManuscriptErasureScope Require Scope.
From ManuscriptErasureShift Require DigitRoom Carrier.
From ManuscriptErasureLifting Require Export OffsetBank.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require Payment.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition scopes z:=it 256 z.
Definition offsets z:=it 320 z.
Definition completion z:=it 384 z.
Definition target z:=it 640 z.
Definition slots z S R M C Q H n k t y i:=nth i[offsets z;R;M;completion z;C;scopes z;S;target z;Q;H;n;k;t;y]Zero.
Lemma offset_room G z:derives G(Le(ArithmeticOffsetShiftEnvelopes.limit(scopes z))(offsets z)).
Proof. apply(Carrier.fee G ArithmeticOffsetShiftEnvelopes.limit (scopes z)(scopes z)64(reflexive _ _));[apply ArithmeticOffsetShiftEnvelopes.limit_subst|vm_compute;lia]. Qed.
Lemma link_room G z:derives G(Le(ArithmeticInterchangeCarrier.limit(offsets z))(completion z)).
Proof. apply(Carrier.fee G ArithmeticInterchangeCarrier.limit (offsets z)(offsets z)64(reflexive _ _));
 [unfold ArithmeticInterchangeCarrier.limit;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity|vm_compute;lia]. Qed.
Lemma donor_room G z n (N:derives G(Le n z)):derives G(Le(width(Add(Add n(scopes z))(offsets z)))(target z)).
Proof.
 eapply transitive;[apply Donor.width_height|].
 change(derives G(Le(it 288(Add(Add n(scopes z))(offsets z)))(it 288(it 32(offsets z))))).
 apply ArithmeticTermTowerBounds.monotone.
 pose(p:=fun i=>nth i[n;scopes z;offsets z]Zero).
 pose proof(ArithmeticTermTowerBounds.expression_bound(Add(Add(Var 0)(Var 1))(Var 2)) G p(offsets z)
 ltac:(intros [|[|[|j]]];[exact(transitive _ _ _ _ N(ArithmeticTermTowerBounds.increasing 320 G z))|
 apply(ArithmeticTermTowerBounds.height_monotone 256 320);lia|apply reflexive|destruct j;apply zero]))as h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Lemma heights G z:derives G(And(Le(Carrier.receiver(target z))(it 1472 z))
 (Le(ArithmeticFiniteSetActions.capacity(Succ(Carrier.receiver(target z))))(it 1480 z))).
Proof. apply and_intro;[apply reflexive|apply(Carrier.fee _ (fun t=>ArithmeticFiniteSetActions.capacity(Succ t)) _ _ 8(reflexive _ _));
 [reflexivity|vm_compute;lia]]. Qed.
Theorem basis_from_code G V H W A z S R M C Q L n k t y
 (v:derives G(Le V z))(w:derives G(Le W z))(raw:derives G(model W A(Succ W)))(old:derives G(TypingProgram.model V A(Succ W)H))
 (sc:derives G(model(scopes z)S(Succ(scopes z))))(orig:derives G(model(offsets z)R(Succ(offsets z))))
 (aux:derives G(ArithmeticOffsetShiftProgram.model(offsets z)R(Succ(offsets z))M(Succ(offsets z))))
 (cm:derives G(model(completion z)C(Succ(completion z))))(dst:derives G(model(target z)Q(Succ(target z))))
 (six:derives G(TypingProgram.model(target z)Q(Succ(target z))L))(cut:derives G(Le k n))(code:derives G(erases V H n t y)):
 derives G(basis(slots z S R M C Q L n k t y)).
Proof.
 pose(N:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 code)v).
 pose(T:=transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 code)v).
 pose(cs:=ArithmeticTermTowerBounds.increasing 256 G z).
 pose(a:=DomainScope.scope G V H W A(scopes z)S old raw sc (transitive _ _ _ _ w cs)
 (Carrier.fee G ArithmeticScopeCarrier.scope_limit V z 256 v (ArithmeticScopeCarrier.scope_limit_subst (Var 0)(fun _=>V))
 ltac:(vm_compute;lia)) n t y code).
 assert(digits:derives G(Le(ManuscriptArithmeticEquations.AgreementScope.scope_width 5)(scopes z)))
 by(eapply transitive;[apply(DigitRoom.room G z)|apply ArithmeticTermTowerBounds.height_monotone;lia]).
 pose(b:=Scope.scope G V H W A(scopes z)S old raw sc(transitive _ _ _ _ w cs)
 (ArithmeticTermTowerBounds.monotone 256 _ _ _ v)digits n t y code).
 pose(e:=slots z S R M C Q L n k t y).
 assert(B:derives G(Le(Add n t)(cap e))).
 { apply ArithmeticAdditionOrder.monotone;[apply ArithmeticAdditionCancellation.extend_right|
 exact(transitive _ _ _ _ T (ArithmeticTermTowerBounds.increasing 320 G z))]. }
 pose(f:=donor_room _ _ _ N).
 pose(c:=Donor.start _ _ _ _ _ (cap e)_ _ _ _ _ _ raw old dst six f B code).
 exact(and_intro _ _ _(and_intro _ _ _ orig(and_intro _ _ _ aux(and_intro _ _ _ cm(link_room _ _))))
 (and_intro _ _ _ sc(and_intro _ _ _ (offset_room _ _)(and_intro _ _ _ a(and_intro _ _ _ b
 (and_intro _ _ _ cut(and_intro _ _ _ dst(and_intro _ _ _ six(and_intro _ _ _ f c))))))))).
Qed.
Print Assumptions basis_from_code.
Print Assumptions heights.
