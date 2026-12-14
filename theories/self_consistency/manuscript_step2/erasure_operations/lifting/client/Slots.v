(** Fixed widths for every numerical row of the generic substitution frame,
    using the callback's 32-stage digit. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax ArithmeticShiftEnvelopes
 ArithmeticSerializationBounds ArithmeticScopeCarrier ArithmeticSubstitutionTransportCarrier ArithmeticFiniteSetActions.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureSubstitute Require Frame.
From ManuscriptErasureLiftingClient Require Import Funding.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition layout z V H W R (q:nat->term) i:=match i with
 |0|6=>it 32 z|1=>V|2=>H|3=>W|4=>R
 |10=>it 384 z|11=>q 0|12=>it 1448 z|13=>q 1
 |14=>it 640 z|15=>q 2|16=>it 896 z|17=>q 3
 |18=>it 936 z|19=>q 4|20=>it 1192 z|21=>q 5|22=>it 288 z|23=>q 6|_=>Zero end.
Definition is_model r:=match r with
 |Frame.source_six|Frame.source_raw|Frame.answer_raw|Frame.target_six|Frame.base_raw|Frame.scope_raw|Frame.shift_raw|
 Frame.target_raw|Frame.seed_raw=>true|_=>false end.
Lemma fee G op a b z (sub:forall t,subst_term(fun _=>t)(op(Var 0))=op t)
 (cost:ArithmeticTermTowerBounds.height(op(Var 0))+a<=b):derives G(Le(op(it a z))(it b z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(op(Var 0))G(fun _=>it a z)(it a z)(fun _=>reflexive _ _))as h.
 rewrite sub,<-ArithmeticTermTowerBounds.iterate_add in h.
 exact(transitive _ _ _ _ h(ArithmeticTermTowerBounds.height_monotone _ _ cost _ _)).
Qed.
Lemma numerical G z V H W R q r (num:is_model r=false)(v:derives G(Le V z))(w:derives G(Le W z)):
 derives G(Frame.row(layout z V H W R q)r).
Proof.
 destruct r;try discriminate;cbn[Frame.row layout].
 1,2:eapply transitive;[first[exact v|exact w]|apply ArithmeticTermTowerBounds.increasing].
 1:apply reflexive.
 all:try solve[unfold Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add;
 apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
 all:try solve[apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia)].
 all:match goal with |-derives _ (Le(?op(it ?a ?root))(it ?b ?root))=>
 apply(fee G op a b root);[intro t;first[apply ArithmeticRawSubstitutionModelSyntax.target_subst|apply ArithmeticShiftEnvelopes.limit_subst|
 apply ArithmeticScopeCarrier.scope_limit_subst|apply ArithmeticSubstitutionTransportCarrier.limit_subst|
 apply ArithmeticSerializationBounds.limit_subst]|abstract(vm_compute;lia)] end.
Qed.
Definition models G e:=forall r,is_model r=true->derives G(Frame.row e r).
Lemma collect G e rs (all:forall r,derives G(Frame.row e r)):derives G(Frame.rows e rs).
Proof. induction rs as [|r rs IH];[apply eq_reflexivity|exact(and_intro _ _ _(all r)IH)]. Qed.
Theorem resources G z V H W R q (v:derives G(Le V z))(w:derives G(Le W z))(m:models G(layout z V H W R q)):
 derives G(subst_formula(layout z V H W R q)(Provider.resources Var)).
Proof.
 apply(Funding.funded G _ z);[|exact v|exact w|apply reflexive].
 apply collect;intro r;destruct(is_model r)eqn:e;[exact(m r e)|exact(numerical _ _ _ _ _ _ _ _ e v w)].
Qed.
Theorem table_codes G z b(h:derives G(Le b(it 1448 z))):
 derives G(Le(ArithmeticFiniteSetActions.capacity(Succ b))(it 1456 z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(ArithmeticFiniteSetActions.capacity(Succ(Var 0)))G(fun _=>b)(it 1448 z)(fun _=>h))as F.
 eapply transitive;[exact F|rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Print Assumptions resources.
