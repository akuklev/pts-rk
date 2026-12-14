(** Install a fixed original dependent function at the selected numeral.
    The open family is specialized by genuine raw Substitute writes. *)
From PTSrk.SelfConsistency Require Import ArithmeticSerializationSyntax ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticSerializationBounds ArithmeticSerializationStructural ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptRoundPropagation Require Actions.
From ManuscriptHigherApplication Require BudgetShift.
From ManuscriptArithmeticEquations Require AgreementOriginalInputs.
From ManuscriptArithmeticTerminal Require ObserverRows.
From Pi1Limits Require Export FixedDegreeEmitCharge.
Local Abbreviation rn:=rename_term. Local Abbreviation row:=FixedDegreeEmitNode.rows.
Local Abbreviation sum:=ObserverRows.sum. Local Abbreviation upper:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation limit:=ArithmeticSerializationBounds.limit.
Lemma image_ren {n}(t:Term nat n) k u f:rn f(image t k u)=image t k(rn f u).
Proof. revert k;induction t;intro k;cbn [image];try match goal with |-context[Nat.eqb ?a ?b]=>destruct(Nat.eqb a b)end;
 try(rewrite ArithmeticArgumentPruning.unary_rename;unfold nc;rewrite AgreementOriginalInputs.literal_ren);
 try (unfold binary;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.pair_rename,IHt1,IHt2);reflexivity. Qed.
Lemma cost_ren {n}(t:Term nat n) k u f:rn f(FixedDegreeEmitOpen.room t k u)=FixedDegreeEmitOpen.room t k(rn f u).
Proof. revert k;induction t;intros k;cbn [FixedDegreeEmitOpen.room rename_term];unfold FixedDegreeEmitOpen.address;
 rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];unfold AgreementNames.quoted_term;
 rewrite !ArithmeticCallSyntax.numeral_rename,!AgreementOriginalInputs.literal_ren,image_ren,?IHt1,?IHt2;
 try reflexivity;apply f_equal;apply ArithmeticCallSyntax.numeral_rename. Qed.
Lemma closed_action t (stable:shift_term t=t):forall f,rn f t=t.
Proof. unfold shift_term in stable;induction t;intro f;cbn [rename_term] in *;try injection stable;intros;
 try reflexivity;try congruence;try (exfalso;lia);f_equal;auto. Qed.

Section Selected.
Context {F B}(p:FixedDegreeEmitPort.port F B).
Local Abbreviation S0:=(numbers p). Local Abbreviation A:=(dom S0).
Local Abbreviation typ:=(PassMachine.full(family p)).
Local Abbreviation c:=(FixedDegreeEmitPort.grade p).
Local Abbreviation h:=(operator_row p).
Local Abbreviation fn:=(SixCode.wire(op p)). Local Abbreviation mf:=(Quotation.labelled h).
Local Abbreviation kf:=(SixCode.certificate h).
Definition degree:=Nat.max(FixedDegreeEmitNumeral.degree S0)(FixedDegreeQuote.stamp h).
Definition enough0:FixedDegreeQuote.stamp(zero_row S0)<=degree :=
 PeanoNat.Nat.le_trans _ _ _ (PeanoNat.Nat.le_max_l _ _)(PeanoNat.Nat.le_max_l _ _).
Definition enoughS:FixedDegreeQuote.stamp(succ_row S0)<=degree :=
 PeanoNat.Nat.le_trans _ _ _ (PeanoNat.Nat.le_max_r _ _)(PeanoNat.Nat.le_max_l _ _).
Definition fixed_op:=FixedDegreeQuote.at_degree h degree(PeanoNat.Nat.le_max_r _ _).
Local Abbreviation dz:=(numeral degree).
Definition static:=[nc 3;nc c;Aterm A;SixCode.wire(family p);fn;kf;mf;dz;numeral 3;numeral c;numeral(Nat.max 4 c)].
Definition cells V:=Add(sum static)(Add V(image typ 0 V)).
Definition prices N:=let V:=At.top_at S0 degree N in
 [At.room S0 degree enough0 enoughS N;numeral(projT1 fixed_op);
 limit fn;RawServices.shift_fee(PassMachine.full(op p));RawServices.price(RawServices.natural 3);
 RawServices.price(RawServices.natural c);RawServices.price(RawServices.maximum 4 c);
 limit V;FixedDegreeEmitOpen.room typ 0 V;upper FixedDegreeEmitCharge.height(cells V)].
Definition room N:=sum(prices N).
Definition members G V:=forall j,derives G(Le(nth j static Zero)(cells V)).
Lemma cell_static G V:members G V.
Proof. intro j;eapply transitive;[apply ObserverRows.at_sum|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma cell_input G x V (fit:derives G(Le x V)):derives G(Le x(cells V)).
Proof. eapply transitive;[exact fit|];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma cell_output G x V (fit:derives G(Le x V)):derives G(Le(image typ 0 x)(cells V)).
Proof. eapply transitive;[apply image_mono,fit|];eapply transitive;apply ArithmeticDigitBounds.extend_left. Qed.
Lemma static_ren f:rn f(sum static)=sum static.
Proof.
 change (ObserverRows.sum(map(rn f)static)=ObserverRows.sum static).
 unfold static;cbn [map];unfold Aterm,SixCode.wire,Quotation.labelled,nc;
 rewrite !AgreementOriginalInputs.literal_ren,!ArithmeticCallSyntax.numeral_rename.
 rewrite (closed_action _ (BudgetShift.certificate _ _ _ _ _ h) f);reflexivity.
Qed.
Lemma cells_ren V f:rn f(cells V)=cells(rn f V).
Proof. unfold cells;cbn [rename_term];rewrite static_ren,image_ren;reflexivity. Qed.
Definition out x q:=FixedDegreeEmitApply.key 3 c (Aterm A)(SixCode.wire(family p))fn kf x q.
Definition answer (b:env)x m q:=row b dz (TypingProgram.ap fn x)(TypingProgram.ap mf m)(out x q)(image typ 0 x)(numeral c).
Local Opaque AgreementScope.scope_width RawServices.shift_fee.
Theorem source G N b Z (M:derives G(Bank.models b))(space:widths G b(room N))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall K g,ArithmeticSourceModelWitnesses.extends J K g->
 forall T x m q, let e:=mapped(rn g)(mapped(rn f)(At.parameters S0 degree N b)) in
 derives K(intact FixedDegreeEmitSyntax.edge T(e 1)(e 2)(e 0)x e)->
 derives K(row(bank e)dz x m q(Aterm A)(numeral 3))->
 derives K(answer(bank e)x m q)->derives K(extra(bank e)(TypingProgram.ap fn x))->
 derives K(rename_formula g(rename_formula f Z))):derives G Z.
Proof.
 assert(in0:In 0 [0;2;4;6]) by(cbn;auto).
 assert(pay:forall n j,In j [0;2;4;6]->derives G(Le(nth n(prices N)Zero)(b j)))by
 (intros;eapply transitive;[apply ObserverRows.at_sum|apply space;assumption]).
 pose(nums:=At.emit S0 degree enough0 enoughS G N b M(pay 0)).
 eapply(inspect _ _ _ _ _ _ nums);intros J f M0 K g M1 T x m q e path xb mb qb number0 aux.
 assert(Mk:derives K(Bank.models(bank e))).
 { pose proof(M0 _ M)as z;rewrite Actions.models_ren in z;pose proof(M1 _ z)as z1;rewrite Actions.models_ren in z1;exact z1. }
 assert(zpay:forall n j,In j [0;2;4;6]->derives K(Le(rn g(rn f(nth n(prices N)Zero)))(bank e j))) by
 (intros n j hj;exact(M1 _ (M0 _ (pay n j hj)))).
 pose(raw:=rawmodel _ _ Mk).
 assert(opr:derives K(FixedDegreeQuote.packet h degree(bank e))).
 { apply(projT2 fixed_op _ _ Mk);intros j hj;pose proof(zpay 1 j hj)as r;
 change (derives K(Le(rn g(rn f(numeral(projT1 fixed_op))))(bank e j))) in r;
 rewrite !ArithmeticCallSyntax.numeral_rename in r;exact r. }
 assert(opx:derives K(extra(bank e)fn)).
 { pose proof(M1 _ (M0 _ (ltac:(apply(and_intro _ (ArithmeticSerializationSyntax.certificate(b 0)(b 1)fn)
 (rawrow Shift[Zero;fn;fn]b));[apply RawServices.serialized;[exact(rawmodel _ _ M)|exact(pay 2 0 in0)]|
 exact(RawServices.issue(RawServices.shift(PassMachine.full(op p)))_ _ _(rawmodel _ _ M)(pay 3 0 in0))]) :derives G(extra b fn))))as r;
 rewrite !extra_ren in r;unfold SixCode.wire in r;rewrite !AgreementOriginalInputs.literal_ren in r;exact r. }
 assert(nn:forall a (idx:nat),nth idx(prices N)Zero=RawServices.price(RawServices.natural a)->
 derives K(rawrow Natural[nc a;numeral a](bank e))).
 { intros a idx eq;pose proof(pay idx 0 in0)as fee;rewrite eq in fee.
 pose proof(RawServices.issue(RawServices.natural a)_ _ _(rawmodel _ _ M)fee) as r;
 change(derives G(rawrow Natural[nc a;numeral a]b))in r;pose proof(M1 _ (M0 _ r))as out0;
 unfold rawrow in out0;rewrite !fact_rename in out0;cbn [map] in out0;unfold nc in out0;
 rewrite !AgreementOriginalInputs.literal_ren,!ArithmeticCallSyntax.numeral_rename in out0;exact out0. }
 pose proof(RawServices.issue(RawServices.maximum 4 c)_ _ _(rawmodel _ _ M)(pay 6 0 in0))as mx.
 change(derives G(rawrow Maximum[numeral 4;numeral c;numeral(Nat.max 4 c)]b))in mx.
 pose proof(M1 _ (M0 _ mx))as mx1;unfold rawrow in mx1;rewrite !fact_rename in mx1;cbn [map] in mx1;rewrite !ArithmeticCallSyntax.numeral_rename in mx1.
 pose(V:=e 1).
 assert(code:derives K(rawrow Code[x](bank e))).
 { apply ArithmeticSerializationStructural.certificate_code;[exact raw| |exact(and_left _ _ _ aux)].
 eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone;exact xb|].
 pose proof(zpay 7 0 in0)as r;change(derives K(Le(rn g(rn f(limit(At.top_at S0 degree N))))(bank e 0)))in r;
 rewrite !ArithmeticSerializationBounds.limit_rename in r;exact r. }
 assert(sr:derives K(rawrow Substitute[Zero;x;SixCode.wire(family p);image typ 0 x](bank e))).
 { apply(FixedDegreeEmitOpen.fill typ 0 eq_refl);[exact raw| |exact code|exact(and_right _ _ _ aux)].
 eapply transitive;[apply room_mono;exact xb|].
 pose proof(zpay 8 0 in0)as r;change(derives K(Le(rn g(rn f(FixedDegreeEmitOpen.room typ 0(At.top_at S0 degree N))))(bank e 0)))in r;
 rewrite !cost_ren in r;exact r. }
 assert(paynode:widths K(bank e)(FixedDegreeEmitApply.bill 3 c dz(Aterm A)(SixCode.wire(family p))(image typ 0 x)fn mf kf x m q)).
 { intros j hj;eapply transitive;[apply(charge_paid 3 c K(cells V))|].
 - intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j0]]]]]]]]]]]]]]];first
 [exact(cell_static K V 0)|exact(cell_static K V 1)|exact(cell_static K V 2)|exact(cell_static K V 3)|exact(cell_static K V 4)|
 exact(cell_input _ _ _ xb)|exact(cell_static K V 5)|exact(cell_input _ _ _ qb)|exact(cell_static K V 6)|exact(cell_input _ _ _ mb)|
 exact(cell_static K V 7)|exact(cell_static K V 8)|exact(cell_static K V 9)|exact(cell_static K V 10)|exact(cell_output _ _ _ xb)].
 - pose proof(zpay 9 j hj)as r;change(derives K(Le(rn g(rn f(upper FixedDegreeEmitCharge.height(cells(At.top_at S0 degree N)))))(bank e j)))in r;
 rewrite !ArithmeticTermTowerBounds.iterate_rename,!cells_ren in r;exact r. }
 change(derives K(row(bank e)(rn g(rn f dz))x m q(Aterm A)(numeral 3))) in number0;
 rewrite !ArithmeticCallSyntax.numeral_rename in number0.
 destruct(FixedDegreeEmitApply.write K(bank e)3 c dz(Aterm A)(SixCode.wire(family p))(image typ 0 x)fn mf kf x m q
 Mk paynode opr number0 opx aux (nn 3 4 eq_refl)(nn c 5 eq_refl)mx1 sr)as [paired newx].
 exact(use J f M0 K g M1 T x m q path number0 paired newx).
Qed.
End Selected.
Print Assumptions source.
