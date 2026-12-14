(** A physical read of a weakened operand cannot distinguish insertion
    immediately before its missing variable from insertion immediately
    after it. The two reads use the same physical certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses
 ArithmeticTypedModelSyntax ArithmeticFusedZeroSelection ArithmeticUniformReadbackShift ArithmeticReadbackRecoveryBounds ArithmeticShiftCommutation
 ArithmeticShiftCancellation ArithmeticShiftSubstitution ArithmeticInterchangeCarrier ArithmeticFactTransport ArithmeticSuccessorDeductions ArithmeticOriginalModelExistence
 ArithmeticFusedSpineVariableResult ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPolynomialShiftSyntax ArithmeticPolynomialShift ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticCallSyntax ArithmeticModelCarrier.
Module ArithmeticFusedResidentLiftedRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation sh M k a b:=(fact(syntax_table M)(Succ(syntax_bound M))Shift[k;a;b]).
Local Abbreviation sub M k u t x:=(fact(syntax_table M)(Succ(syntax_bound M))Substitute[k;u;t;x]).
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation syn:=ArithmeticReadbackRecoveryBounds.destination. Local Abbreviation aux:=ArithmeticReadbackRecoveryBounds.normal.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma in_model G M P X n k t a d H a0 a1 H0 H1 (mm:derives G(conditions M))(mp:derives G(conditions P))
 (bs:derives G(Le(syn X d)(syntax_bound P)))(bn:derives G(Le(aux X d)(normal_bound P)))
 (fit:derives G(Le k n))(nn:derives G(Le(Succ(Succ n))X))(ba0:derives G(Le a0 X))(ba1:derives G(Le a1 X))(bh0:derives G(Le H0 X))(bh1:derives G(Le H1 X))
 (original:derives G(sh M k t a))(read:derives G(rd M(Succ n)a d H))(sa0:derives G(sh M k a a0))(sa1:derives G(sh M(Succ k)a a1))
 (s0:derives G(sh M k H H0))(s1:derives G(sh M(Succ k)H H1)):derives G(Eq H0 H1).
Proof.
 pose(mr:=original_model _ _ mm). pose(norm:=normal_model _ _ mm).
 pose(pr:=original_model _ _ mp). pose(pn:=normal_model _ _ mp).
 pose(same:=ArithmeticShiftCommutation.shift_commute G _ _ k k t a a a0 a1 mr(reflexive _ _)original sa0 original sa1).
 pose(first:=ArithmeticUniformReadbackShift.transport G _ _ _ _ X d _ _ _ _ true(Succ n)k a d H a0 H0 mr norm pr pn bs bn read sa0 s0
 (transitive _ _ _ _ fit(ArithmeticCallBounds.forget_successor _ _ _ (reflexive G(Succ n))))nn ba0(reflexive _ _)bh0).
 pose(second:=ArithmeticUniformReadbackShift.transport G _ _ _ _ X d _ _ _ _ true(Succ n)(Succ k)a d H a1 H1 mr norm pr pn bs bn read sa1 s1
 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ fit)nn ba1(reflexive _ _)bh1).
 eapply(ArithmeticTypedSourcePackets.unique G P(Succ(Succ n))a1 d d H0 H1 mp);[eapply ArithmeticFactTransport.transport;[|exact first];eqs|exact second].
Qed.

Theorem same G M n k t a d H a0 a1 H0 H1 (mm:derives G(conditions M))(fit:derives G(Le k n))
 (original:derives G(sh M k t a))(read:derives G(rd M(Succ n)a d H))(sa0:derives G(sh M k a a0))(sa1:derives G(sh M(Succ k)a a1))
 (s0:derives G(sh M k H H0))(s1:derives G(sh M(Succ k)H H1)):derives G(Eq H0 H1).
Proof.
 pose(X:=sum[Succ(Succ n);a0;a1;H0;H1]). pose(w:=Add(syn X d)(aux X d)).
 assert(bs:derives G(Le(syn X d)w))by apply ArithmeticAdditionCancellation.extend_right.
 assert(bn:derives G(Le(aux X d)w))by apply ArithmeticDigitBounds.extend_left.
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J g R N T A m _ _ _ _ cfg.
 pose(P:=ArithmeticTypedModelSyntax.instance(rn g w)R N T A).
 pose proof(m _ bs)as p;cbn[rename_formula]in p;rewrite ArithmeticReadbackRecoveryBounds.destination_rename in p.
 pose proof(m _ bn)as q;cbn[rename_formula]in q;rewrite ArithmeticReadbackRecoveryBounds.normal_rename in q.
 eapply(in_model J(rename_parameters g M)P(rn g X)(rn g n)(rn g k)(rn g t)(rn g a)(rn g d)(rn g H)
 (rn g a0)(rn g a1)(rn g H0)(rn g H1)ltac:(lift m mm conditions_rename)cfg
 (transitive _ _ _ _ p(ArithmeticTypedModelSyntax.syntax_cover _ _))(transitive _ _ _ _ q(ArithmeticTypedModelSyntax.normal_cover _ _))(m _ fit)).
 - apply(m(Le(Succ(Succ n))X));unfold X;ArithmeticFusedZeroSelection.pick.
 - apply(m(Le a0 X));unfold X;ArithmeticFusedZeroSelection.pick.
 - apply(m(Le a1 X));unfold X;ArithmeticFusedZeroSelection.pick.
 - apply(m(Le H0 X));unfold X;ArithmeticFusedZeroSelection.pick.
 - apply(m(Le H1 X));unfold X;ArithmeticFusedZeroSelection.pick.
 - lift m original fact_rename.
 - lift m read ArithmeticTypedSourcePackets.read_rename.
 - lift m sa0 fact_rename. - lift m sa1 fact_rename. - lift m s0 fact_rename. - lift m s1 fact_rename.
Qed.

(** Removing the missing binder and inserting it again gives the very
    same output, for every replacement used in the removal. *)
Lemma restore G M H H0 H1 u v result back z (mm:derives G(conditions M))(equal:derives G(Eq H0 H1))
 (h0:derives G(sh M Zero H H0))(h1:derives G(sh M(Succ Zero)H H1))(value:derives G(sub M Zero u H result))
 (shifted:derives G(sh M Zero result back))(arg:derives G(sh M Zero u v))(last:derives G(sub M Zero v H1 z)):derives G(Eq back H).
Proof.
 pose(mr:=original_model _ _ mm).
 assert(image:derives G(sh M Zero H H1))by(eapply ArithmeticFactTransport.transport;[|exact h0];eqs).
 pose(cancel:=ArithmeticShiftCancellation.cancel G _ _ Zero v H H1 z mr image last).
 pose(W:=ArithmeticInterchangeCarrier.limit(syntax_bound M)).
 eapply(ArithmeticFusedSpineVariableResult.original G W);intros J g m R table.
 pose proof(m _ mr)as orig;rewrite model_rename in orig.
 assert(size:derives J(Le(ArithmeticInterchangeCarrier.limit(rn g(syntax_bound M)))(rn g W))).
 {unfold W;rewrite ArithmeticInterchangeCarrier.limit_rename;apply reflexive. }
 eapply transitivity;[|exact(m _ cancel)].
 exact(ArithmeticShiftSubstitution.original_square J _ _ _ _ Zero Zero(rn g u)(rn g v)(rn g H)(rn g result)(rn g back)(rn g H1)(rn g z)
 orig table size(reflexive _ _)ltac:(lift m value fact_rename)ltac:(lift m shifted fact_rename)ltac:(lift m arg fact_rename)ltac:(lift m h1 fact_rename)ltac:(lift m last fact_rename)).
Qed.

Local Abbreviation cap:=ArithmeticPolynomialShiftSyntax.capacity.
Local Abbreviation scope M n t:=(fact(syntax_table M)(Succ(syntax_bound M))Scope[n;t]).
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Lemma shift_at G M n k t X (mm:derives G(conditions M))(space:derives G(Le(cap n t)(syntax_bound M)))
 (cut:derives G(Le k n))(sc:derives G(scope M n t))
 (go:forall J g a,move G J g->derives J(sh(rename_parameters g M)(rn g k)(rn g t)a)->derives J(rename_formula g X)):derives G X.
Proof.
 eapply ex_elim;[exact(ArithmeticPolynomialShift.construct G _ _ _ _ n k t(original_model _ _ mm)(original_model _ _ mm)space cut sc)|].
 match goal with |-derives (?H::?C) _=>eapply(go (H::C) Datatypes.S(Var 0)(ArithmeticSourceModelWitnesses.under_binder G H));exact(and_left _ _ _ (and_right _ _ _ (here C H)))end.
Qed.
Local Ltac capacity m room:=let z:=fresh in pose proof(m _ room)as z;cbn[rename_formula]in z;rewrite ArithmeticPolynomialShiftSyntax.capacity_rename in z;exact z.

Lemma second G M n k t a d H a0 H0 H1 (mm:derives G(conditions M))(fit:derives G(Le k n))
 (space:derives G(Le(cap(Succ n)a)(syntax_bound M)))(sc:derives G(scope M(Succ n)a))
 (original:derives G(sh M k t a))(read:derives G(rd M(Succ n)a d H))(sa0:derives G(sh M k a a0))
 (s0:derives G(sh M k H H0))(s1:derives G(sh M(Succ k)H H1)):derives G(Eq H0 H1).
Proof.
 eapply(shift_at G M(Succ n)(Succ k)a _ mm space(ArithmeticSuccessorDeductions.successor_monotone _ _ _ fit)sc).
 intros J g a1 m sa1.
 exact(same J(rename_parameters g M)(rn g n)(rn g k)(rn g t)(rn g a)(rn g d)(rn g H)(rn g a0)a1(rn g H0)(rn g H1)
 ltac:(lift m mm conditions_rename)(m _ fit)ltac:(lift m original fact_rename)ltac:(lift m read ArithmeticTypedSourcePackets.read_rename)
 ltac:(lift m sa0 fact_rename)sa1 ltac:(lift m s0 fact_rename)ltac:(lift m s1 fact_rename)).
Qed.
Lemma in_source G M n k t a d H H0 H1 (mm:derives G(conditions M))(fit:derives G(Le k n))
 (space:derives G(Le(cap(Succ n)a)(syntax_bound M)))(sc:derives G(scope M(Succ n)a))
 (original:derives G(sh M k t a))(read:derives G(rd M(Succ n)a d H))
 (s0:derives G(sh M k H H0))(s1:derives G(sh M(Succ k)H H1)):derives G(Eq H0 H1).
Proof.
 eapply(shift_at G M(Succ n)k a _ mm space(transitive _ _ _ _ fit(ArithmeticCallBounds.forget_successor _ _ _ (reflexive G(Succ n))))sc).
 intros J g a0 m first.
 exact(second J(rename_parameters g M)(rn g n)(rn g k)(rn g t)(rn g a)(rn g d)(rn g H)a0(rn g H0)(rn g H1)
 ltac:(lift m mm conditions_rename)(m _ fit)ltac:(capacity m space)ltac:(lift m sc fact_rename)ltac:(lift m original fact_rename)
 ltac:(lift m read ArithmeticTypedSourcePackets.read_rename)first ltac:(lift m s0 fact_rename)ltac:(lift m s1 fact_rename)).
Qed.

(** All insertion tables may differ from the checker carrying the read.
    Its input scope and both additional shifts are constructed in EA. *)
Theorem at_read G P W R n k t a d H H0 H1 (mp:derives G(conditions P))(mr:derives G(model W R(Succ W)))(fit:derives G(Le k n))
 (original:derives G(fact R(Succ W)Shift[k;t;a]))(read:derives G(rd P(Succ n)a d H))
 (s0:derives G(fact R(Succ W)Shift[k;H;H0]))(s1:derives G(fact R(Succ W)Shift[Succ k;H;H1])):derives G(Eq H0 H1).
Proof.
 pose(w:=sum[W;syntax_bound P;normal_bound P;cap(Succ n)a;invoke Scope[Succ n;a]]).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J g Ro N T A m _ _ _ _ cfg.
 pose(M:=ArithmeticTypedModelSyntax.instance(rn g w)Ro N T A). pose(P1:=rename_parameters g P).
 pose(cs:=ArithmeticTypedModelSyntax.syntax_cover J(rn g w)). pose(cn:=ArithmeticTypedModelSyntax.normal_cover J(rn g w)).
 pose(cfg0:=ltac:(lift m mp conditions_rename):derives J(conditions P1)).
 assert(inc:derives J(ArithmeticTypedSourceTransfer.includes P1 M)).
 {apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact cfg0|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact cfg|apply and_intro]].
  - eapply transitive;[apply(m(Le(syntax_bound P)w));unfold w;ArithmeticFusedZeroSelection.pick|exact cs].
  - eapply transitive;[apply(m(Le(normal_bound P)w));unfold w;ArithmeticFusedZeroSelection.pick|exact cn]. }
 pose(rd1:=ltac:(lift m read ArithmeticTypedSourcePackets.read_rename):derives J(rd P1(Succ(rn g n))(rn g a)(rn g d)(rn g H))).
 assert(source:derives J(scope M(Succ(rn g n))(rn g a))).
 {eapply(ArithmeticReadbackScopes.endpoint_scope J ArithmeticReadbackScopeSyntax.NormalRead false _ _ _ _ _ _ (Succ(rn g n))(rn g a)(rn g d)(rn g H));
  [exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ inc)))|exact(original_model _ _ cfg0)|exact(original_model _ _ cfg)|exact(normal_model _ _ cfg0)|exact rd1|].
  eapply transitive;[|exact cs];pose proof(m(Le(invoke Scope[Succ n;a])w)ltac:(unfold w;ArithmeticFusedZeroSelection.pick))as z;
  cbn[rename_formula]in z;rewrite ArithmeticCallSyntax.invoke_rename in z;exact z. }
 assert(space:derives J(Le(cap(Succ(rn g n))(rn g a))(syntax_bound M))).
 {eapply transitive;[|exact cs];pose proof(m(Le(cap(Succ n)a)w)ltac:(unfold w;ArithmeticFusedZeroSelection.pick))as z;
  cbn[rename_formula]in z;rewrite ArithmeticPolynomialShiftSyntax.capacity_rename in z;exact z. }
 pose(wb:=transitive _ _ _ _ (m(Le W w)ltac:(unfold w;ArithmeticFusedZeroSelection.pick))cs).
 pose(move_fact:=fun args=>ArithmeticModelCarrier.original_fact J(rn g W)(syntax_bound M)(rn g R)(syntax_table M)Shift args wb
 ltac:(lift m mr model_rename)(original_model _ _ cfg)).
 eapply(in_source J M(rn g n)(rn g k)(rn g t)(rn g a)(rn g d)(rn g H)(rn g H0)(rn g H1)cfg(m _ fit)space source).
 - apply move_fact;lift m original fact_rename.
 - exact(ArithmeticTypedSourceTransfer.auxiliary J P1 M ArithmeticNormalizedProgram.ReadN _ inc rd1).
 - apply move_fact;lift m s0 fact_rename.
 - apply move_fact;lift m s1 fact_rename.
Qed.
End ArithmeticFusedResidentLiftedRead.
Print Assumptions ArithmeticFusedResidentLiftedRead.same.
Print Assumptions ArithmeticFusedResidentLiftedRead.restore.
Print Assumptions ArithmeticFusedResidentLiftedRead.at_read.
