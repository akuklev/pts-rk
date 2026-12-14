From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds ArithmeticSubstitutionComposition ArithmeticTermTowerBounds ArithmeticPolynomialTermEnvelope
 ArithmeticBoundedWorkerLogarithm ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier ArithmeticRawSubstitutionModelSyntax
 ArithmeticTypedVariable ArithmeticCallSyntax ArithmeticAffineIterationEnvelope ArithmeticPairEnvelope.
From ManuscriptHigherApplication Require BudgetShift.
From ManuscriptArithmeticTerminal Require ObserverRows.
From Pi1Limits Require Export FixedDegreeAdmitStep.
Local Abbreviation st:=subst_term.
Local Abbreviation D:=ArithmeticPolynomialTermEnvelope.depth.
Local Abbreviation deg:=ArithmeticBoundedWorkerLogarithm.degree.
Local Abbreviation app:=TypingProgram.ap.
Local Abbreviation wire:=SixCode.wire.
Local Abbreviation fields:=RoundLogic.fields.
Local Abbreviation stock:=FixedDegreeAdmitStock.stock.
Definition stationary_wire {n}(t:expr n) f:st f(wire t)=wire t:=lit_sub _ _.
Lemma label_sub {n D0 t A g}(j:@judgment n D0 t A g) f:st f(Quotation.labelled j)=Quotation.labelled j.
Proof. apply lit_sub. Qed.
Lemma cert_sub {n D0 t A g}(j:@judgment n D0 t A g) f:st f(SixCode.certificate j)=SixCode.certificate j.
Proof. apply stationary,BudgetShift.certificate. Qed.
Ltac patchlhs t:=lazymatch goal with |- _ = ?rhs => change(t=rhs) end.
Lemma k_sub a c A B h hk u uk f:st f(FixedDegreeEmitApply.key a c A B h hk u uk)=
 FixedDegreeEmitApply.key a c(st f A)(st f B)(st f h)(st f hk)(st f u)(st f uk).
Proof. patchlhs(TypingProgram.node CApplication [st f(nc a);st f(nc c);st f A;st f B;st f h;st f u;st f hk;st f uk]).
 unfold nc;rewrite !lit_sub;reflexivity. Qed.
Lemma ap_sub h u f:st f(app h u)=app(st f h)(st f u).
Proof. reflexivity. Qed.
Lemma charge_sub a c d A B Y h m q x l k f:
 st f(FixedDegreeEmitApply.bill a c d A B Y h m q x l k)=
 FixedDegreeEmitApply.bill a c(st f d)(st f A)(st f B)(st f Y)(st f h)(st f m)(st f q)(st f x)(st f l)(st f k).
Proof.
 pose (v:=fields[nc a;nc c;A;B;h;x;q;k;m;l;d;numeral a;numeral c;numeral(Nat.max(S a)c);Y](fun _=>x)).
 patchlhs(st f(st v (FixedDegreeEmitCharge.charge Var))).
 rewrite ArithmeticSubstitutionComposition.term_comp.
 patchlhs(FixedDegreeEmitCharge.charge (mapped(st f)v)).
 assert(point:forall j,mapped(st f)v j=
 fields[nc a;nc c;st f A;st f B;st f h;st f x;st f q;st f k;st f m;st f l;st f d;numeral a;numeral c;numeral(Nat.max(S a)c);st f Y](fun _=>st f x)j).
 { intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]]];first[apply lit_sub|apply ArithmeticCallSyntax.numeral_subst|reflexivity]. }
 unfold FixedDegreeEmitCharge.charge;repeat rewrite point;reflexivity.
Qed.
Lemma cancel_sub V f:st f(FixedDegreeAdmitCancel.room V)=FixedDegreeAdmitCancel.room(st f V).
Proof. unfold FixedDegreeAdmitCancel.room,FixedDegreeAdmitCancel.donor;rewrite ArithmeticRawSubstitutionModelSyntax.target_subst,
 ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma prod_sub a c A B f:st f(TypingProgram.prod(nc a)(nc c)A B)=TypingProgram.prod(nc a)(nc c)(st f A)(st f B).
Proof. patchlhs (TypingProgram.prod(st f(nc a))(st f(nc c))(st f A)(st f B));unfold nc;rewrite !lit_sub;reflexivity. Qed.
Lemma scope_sub n f:st f(AgreementScope.scope_width n)=AgreementScope.scope_width n.
Proof. apply ArithmeticCallSyntax.numeral_subst. Qed.
Lemma add_sub u v f:st f(Add u v)=Add(st f u)(st f v).
Proof. reflexivity. Qed.
Local Opaque RawServices.price AgreementScope.scope_width RawServices.shift_fee FixedDegreeEmitApply.bill FixedDegreeAdmitCancel.room.
Lemma cost_sub S0 d v f : st f(cost S0 d v)=cost S0(st f d)(mapped(st f)v).
Proof.
 unfold cost;rewrite sum_sub;apply f_equal;unfold prices;cbn [map].
 rewrite !charge_sub,ArithmeticSerializationBounds.limit_subst,cut_sub,open_sub,!ArithmeticCallSyntax.invoke_subst,cancel_sub,
 !cap_sub,!max_sub,shift_sub. cbn [map].
 unfold target,guard;repeat first[rewrite prod_sub|rewrite ap_sub|rewrite k_sub|rewrite stationary_wire|rewrite label_sub|rewrite cert_sub].
 unfold scope_job;cbn [projT1];rewrite scope_sub,add_sub,!ap_sub,!stationary_wire.
 reflexivity.
Qed.
Definition toll S0 d:=ArithmeticTermTowerBounds.height(cost S0 d Var).
Lemma pay S0 d (v:env) G V (closed:forall f,st f d=d)(fit:forall j,derives G(Le(v j)V)):
 derives G(Le(cost S0 d v)(ArithmeticTermTowerBounds.iterate(toll S0 d)V)).
Proof. pose proof(ArithmeticTermTowerBounds.expression_bound(cost S0 d Var) G v V fit)as H;rewrite cost_sub,closed in H;exact H. Qed.
