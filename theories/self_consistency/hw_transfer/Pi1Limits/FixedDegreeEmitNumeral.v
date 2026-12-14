(** The index is an EA term. A single fixed degree and an elementary term
    in the index fund every row of the numeral, including its raw tape. *)
From Stdlib Require Import Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds ArithmeticSerializationStructural
 ArithmeticPairEnvelope ArithmeticCallBounds ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticTerminal Require ObserverRows.
From Pi1Limits Require Export FixedDegreeEmitStock FixedDegreeEmitIteration.
Local Abbreviation rows:=FixedDegreeEmitNode.rows.
Local Abbreviation call:=RoundLogic.call. Local Abbreviation rn:=rename_term.
Local Abbreviation sum:=ObserverRows.sum.
Module At.
Section Fixed.
Variable S0:stock.
Local Abbreviation A:=(dom S0).
Local Abbreviation z0:=(zero_row S0). Local Abbreviation s0:=(succ_row S0).
Variable degree:nat.
Hypotheses (zpay:FixedDegreeQuote.stamp z0<=degree) (spay:FixedDegreeQuote.stamp s0<=degree).
Local Abbreviation dz:=(numeral degree).
Definition zero_job:=FixedDegreeQuote.at_degree z0 degree zpay.
Definition succ_job:=FixedDegreeQuote.at_degree s0 degree spay.
Local Abbreviation f:=(SixCode.wire(s S0)). Local Abbreviation fm:=(Quotation.labelled s0).
Local Abbreviation fk:=(SixCode.certificate s0).
Local Abbreviation x0:=(SixCode.wire(z S0)). Local Abbreviation xm:=(Quotation.labelled z0).
Local Abbreviation xk:=(SixCode.certificate z0).
Definition initial_fields:=[Aterm A;f;fm;fk;dz;x0;xm;xk].
Definition base:=padded initial_fields.
Definition top_at N:=ceil base N.
Definition parameters N (b:env):=RoundLogic.fields[N;top_at N;x0;f;fm;fk;dz;base]b.
Definition prices N:=[numeral(projT1 zero_job);numeral(projT1 succ_job);
 ArithmeticSerializationBounds.limit f;RawServices.shift_fee(PassMachine.full(s S0));
 ArithmeticSerializationBounds.limit x0;RawServices.shift_fee(PassMachine.full(z S0));
 RawServices.price(RawServices.natural 3);RawServices.price(RawServices.maximum 4 3);
 node_room(top_at N);ArithmeticSerializationBounds.limit(top_at N);FixedDegreeEmitCut.fee(PassMachine.full A)(top_at N)].
Definition room N:=sum(prices N).
Definition result N b:=RoundChain.state edge(label A) N(parameters N b).
Lemma bank_id N b i:bank(parameters N b)i=b i.
Proof. reflexivity. Qed.
Local Opaque AgreementScope.scope_width RawServices.shift_fee FixedDegreeEmitCircuit.node_room.
Theorem emit G N b (models0:derives G(Bank.models b))(space:widths G b(room N)):
 derives G(result N b).
Proof.
 pose (e:=parameters N b).
 assert(pay:forall n j, In j [0;2;4;6]->derives G(Le(nth n(prices N)Zero)(b j))).
 { intros n j member;eapply transitive;[apply ObserverRows.at_sum|apply space,member]. }
 assert(zmem:In 0 [0;2;4;6]) by (cbn;auto).
 pose(zpacket:=projT2 zero_job G b models0 (pay 0)).
 pose proof(projT2 succ_job G b models0 (pay 1)) as spacket.
 change(derives G(rows b dz f fm fk (TypingProgram.prod(nc 3)(nc 3)(Aterm A)(SixCode.wire(ren fsucc A)))(numeral 4)))in spacket.
 rewrite (raised_wire A) in spacket.
 pose(raw:=rawmodel _ _ models0).
 assert(zextra:derives G(extra b x0)).
 { apply and_intro;[apply RawServices.serialized;[exact raw|exact(pay 4 0 zmem)]|
 exact(RawServices.issue(RawServices.shift(PassMachine.full(z S0))) _ _ _ raw(pay 5 0 zmem))]. }
 assert(fr:ready A G e).
 { constructor.
   - exact models0.
   - exact spacket.
   - apply and_intro;[apply RawServices.serialized;[exact raw|exact(pay 2 0 zmem)]|
     exact(RawServices.issue(RawServices.shift(PassMachine.full(s S0))) _ _ _ raw(pay 3 0 zmem))].
   - exact(RawServices.issue(RawServices.natural 3) G (b 0)(b 1) raw(pay 6 0 zmem)).
   - exact(RawServices.issue(RawServices.maximum 4 3) G (b 0)(b 1) raw(pay 7 0 zmem)).
   - apply five.
   - intros [|[|[|[|[|[|j]]]]]];first[exact(initial G initial_fields 0)|exact(initial G initial_fields 1)|
     exact(initial G initial_fields 2)|exact(initial G initial_fields 3)|exact(initial G initial_fields 4)].
   - apply reflexive.
   - exact(pay 8).
   - exact(pay 9 0 zmem).
   - exact(pay 10 0 zmem). }
 pose(F0:=fun i=>FixedDegreeEmitGrowth.begin G FixedDegreeEmitCircuit.k base _ (initial G initial_fields i)).
 pose(B:=fun t h=>visible A G e Zero t fr (zero _ _) h).
 apply(FixedDegreeEmitLoop.run G (ready A) edge (label A) e ltac:(constructor) (small_label A)(move A)(advance A)fr).
 - exact(B _ (F0 5)).
 - apply(put G A e Zero x0 xm xk (B _ (F0 6))(B _ (F0 7))).
   exact(and_intro _ _ _ (F0 5)(and_intro _ _ _ (F0 6)(and_intro _ _ _ (F0 7)(and_intro _ _ _ zpacket zextra)))).
Qed.
End Fixed.
End At.

Definition degree S0:=Nat.max(FixedDegreeQuote.stamp(zero_row S0))(FixedDegreeQuote.stamp(succ_row S0)).
Definition parameters S0:=At.parameters S0 (degree S0).
Definition result S0:=At.result S0 (degree S0).
Definition room S0:=At.room S0 (degree S0)(Nat.le_max_l _ _)(Nat.le_max_r _ _).
Definition emit S0:=At.emit S0 (degree S0)(Nat.le_max_l _ _)(Nat.le_max_r _ _).
Definition compile:=emit constants.
Print Assumptions compile.
