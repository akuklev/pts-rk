(** Simultaneously extend the number and its admission with three real
    application writes. All three use the same cap and the same receivers. *)
From PTSrk.SelfConsistency Require Import ArithmeticScopeWeakening ArithmeticScopeConstructors
 ArithmeticBinaryConstructors ArithmeticShiftConstructors ArithmeticSerializationStructural ArithmeticSerializationBounds.
From ManuscriptArithmeticTerminal Require ObserverRows.
From Pi1Limits Require Export FixedDegreeAdmitFamily.
Local Abbreviation row:=FixedDegreeEmitNode.rows.
Local Abbreviation app:=TypingProgram.ap.
Local Abbreviation K:=FixedDegreeEmitApply.key.
Local Abbreviation wf:=SixCode.wire.
Local Abbreviation sig:=SixCode.certificate.
Local Abbreviation lab:=Quotation.labelled.
Local Abbreviation num:=numeral.
Local Abbreviation bill:=FixedDegreeEmitApply.bill.
Local Abbreviation sum:=ObserverRows.sum.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Section Program.
Variable S0:FixedDegreeAdmitStock.stock.
Local Abbreviation numstock:=(FixedDegreeAdmitStock.number S0). Local Abbreviation A:=(dom numstock).
Local Abbreviation p:=(FixedDegreeAdmitStock.pred S0). Local Abbreviation s:=(FixedDegreeEmitStock.s numstock).
Local Abbreviation h:=(FixedDegreeAdmitStock.step S0).
Local Abbreviation outerty:=(outer p s).
Local Abbreviation sj:=(succ_row numstock). Local Abbreviation hj:=(FixedDegreeAdmitStock.action S0).
Definition advance (v:env):env:=
 let x:=v 0 in let xm:=v 1 in let xk:=v 2 in
 let u:=v 3 in let um:=v 4 in let uk:=v 5 in
 let sx:=app(wf s)x in let hx:=app(wf h)x in
 let kn:=K 3 3(wf A)(wf A)(wf s)(sig sj)x xk in
 let kh:=K 3 13(wf A)(wf outerty)(wf h)(sig hj)x xk in
 RoundLogic.fields [sx;app(lab sj)xm;kn;app hx u;app(app(lab hj)xm)um;
 K 12 12(guard(wf p)x)(guard(wf p)sx)hx kh u uk] (fun _=>Zero).
Definition joint (b:env)d(v:env) :=
 And(row b d(v 0)(v 1)(v 2)(wf A)(num 3))
 (And(extra b(v 0))(And(row b d(v 3)(v 4)(v 5)(guard(wf p)(v 0))(num 12))(extra b(v 3)))).
Definition inputs b d :=
 And(row b d(wf s)(lab sj)(sig sj)(arrow A)(num 4))
 (And(extra b(wf s))(And(row b d(wf h)(lab hj)(sig hj)(wf(product 3 13 A outerty))(num 13))(extra b(wf h)))).
Definition prices d (v:env):=
 let x:=v 0 in let xm:=v 1 in let xk:=v 2 in let u:=v 3 in
 let sx:=app(wf s)x in let gx:=guard(wf p)x in let gy:=guard(wf p)sx in
 let hx:=app(wf h)x in let kh:=K 3 13(wf A)(wf outerty)(wf h)(sig hj)x xk in
 [bill 3 3 d(wf A)(wf A)(wf A)(wf s)(lab sj)(sig sj)x xm xk;
 bill 3 13 d(wf A)(wf outerty)(target(wf p)(wf s)x)(wf h)(lab hj)(sig hj)x xm xk;
 bill 12 12 d gx gy gy hx(app(lab hj)xm)kh u(v 4)(v 5);
 ArithmeticSerializationBounds.limit x;FixedDegreeEmitCut.fee(PassMachine.full A)x;
 FixedDegreeEmitOpen.room(PassMachine.full outerty)0 x;
 invoke Scope [Zero;gy];invoke Scope [Succ Zero;gy];invoke Shift [Zero;gy;gy];
 FixedDegreeAdmitCancel.room(Add u gy);
 RawServices.price(RawServices.natural 3);RawServices.price(RawServices.natural 12);RawServices.price(RawServices.natural 13);
 RawServices.price(RawServices.maximum 4 3);RawServices.price(RawServices.maximum 4 13);RawServices.price(RawServices.maximum 13 12);
 projT1(scope_job 0 (PassMachine.full p));RawServices.shift_fee(PassMachine.full p)].
Definition cost d v:=sum(prices d v).
Local Opaque RawServices.price AgreementScope.scope_width RawServices.shift_fee FixedDegreeEmitApply.bill FixedDegreeAdmitCancel.room.
Theorem write G b d v (models:derives G(Bank.models b))(space:widths G b(cost d v))
 (heads:derives G(inputs b d))(old:derives G(joint b d v)):derives G(joint b d(advance v)).
Proof.
 assert(pay:forall n,widths G b(nth n(prices d v)Zero))by
 (intros n j m;eapply transitive;[apply ObserverRows.at_sum|apply space,m]).
 assert(rawpay:forall n,derives G(Le(nth n(prices d v)Zero)(b 0)))by(intro n;apply(pay n);cbn;auto).
 pose(raw:=rawmodel _ _ models). pose(aux:=L _ _ _(R _ _ _ old)).
 pose(code:=ArithmeticSerializationStructural.certificate_code G _ _ _ raw (rawpay 3)(L _ _ _ aux)).
 pose(ca:=FixedDegreeEmitCut.cut (PassMachine.full A) G _ _ (v 0) raw (rawpay 4) code(R _ _ _ aux)).
 pose proof(fill (PassMachine.full outerty)0 eq_refl G _ _ (v 0)raw(rawpay 5)code(R _ _ _ aux))as ch.
 rewrite head_image in ch.
 pose(n3:=RawServices.issue(RawServices.natural 3)G _ _ raw(rawpay 10)).
 pose(n12:=RawServices.issue(RawServices.natural 12)G _ _ raw(rawpay 11)).
 pose(n13:=RawServices.issue(RawServices.natural 13)G _ _ raw(rawpay 12)).
 pose(m43:=RawServices.issue(RawServices.maximum 4 3)G _ _ raw(rawpay 13)).
 pose(m413:=RawServices.issue(RawServices.maximum 4 13)G _ _ raw(rawpay 14)).
 pose(m1312:=RawServices.issue(RawServices.maximum 13 12)G _ _ raw(rawpay 15)).
 destruct(FixedDegreeEmitApply.write G b 3 3 d (wf A)(wf A)(wf A)(wf s)(lab sj)(sig sj)(v 0)(v 1)(v 2)
 models (pay 0)(L _ _ _ heads)(L _ _ _ old)(L _ _ _(R _ _ _ heads))aux n3 n3 m43 ca)as [numrow sxextra].
 destruct(FixedDegreeEmitApply.write G b 3 13 d (wf A)(wf outerty)(target(wf p)(wf s)(v 0))(wf h)(lab hj)(sig hj)(v 0)(v 1)(v 2)
 models(pay 1)(L _ _ _(R _ _ _(R _ _ _ heads)))(L _ _ _ old)(R _ _ _(R _ _ _(R _ _ _ heads)))aux n3 n13 m413 ch)as [partial hxextra].
 pose(gy:=guard(wf p)(app(wf s)(v 0))).
 pose(gs:=projT2(scope_job 0 (PassMachine.full p)) G b models(pay 16)).
 pose(gl:=RawServices.issue(RawServices.shift(PassMachine.full p)) G _ _ raw(rawpay 17)).
 assert(sc:derives G(rawrow Scope[Zero;gy] b)).
 { eapply(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode);[exact raw|exact gs|exact(L _ _ _ numrow)|exact(rawpay 6)]. }
 pose(sc1:=ArithmeticScopeWeakening.scope_weaken G _ _ Zero(Succ Zero)gy raw(zero _ _)sc(rawpay 7)).
 assert(sh:derives G(rawrow Shift[Zero;gy;gy] b)).
 { eapply(ArithmeticShiftConstructors.node G ArithmeticBinaryConstructors.AppNode);[exact raw|exact gl|exact(R _ _ _ sxextra)|exact(rawpay 8)]. }
 pose(orow:=L _ _ _(R _ _ _(R _ _ _ old))).
 pose(cancel:=FixedDegreeAdmitCancel.write G _ _ (Add(v 3)gy)(v 3)gy gy raw(rawpay 9)
 (ArithmeticAdditionCancellation.extend_right _ _ _)(ArithmeticDigitBounds.extend_left _ _ _)(L _ _ _ orow)sc1 sh).
 destruct(FixedDegreeEmitApply.write G b 12 12 d (guard(wf p)(v 0)) gy gy _ _ _ (v 3)(v 4)(v 5)
 models(pay 2)partial orow hxextra(R _ _ _(R _ _ _(R _ _ _ old)))n12 n12 m1312 cancel)as [gu grow].
 exact(and_intro _ _ _ numrow(and_intro _ _ _ sxextra(and_intro _ _ _ gu grow))).
Qed.
End Program.
Print Assumptions write.
