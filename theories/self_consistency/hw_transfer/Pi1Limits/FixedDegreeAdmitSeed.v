From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds.
From Pi1Limits Require Export FixedDegreeAdmitStep.
Local Abbreviation stock:=FixedDegreeAdmitStock.stock.
Section Source.
Variable p:stock.
Variable padding:nat.
Local Abbreviation numbers:=(FixedDegreeAdmitStock.number p).
Local Abbreviation zj:=(zero_row numbers).
Local Abbreviation sj:=(succ_row numbers).
Local Abbreviation ij:=(FixedDegreeAdmitStock.initial p).
Local Abbreviation hj:=(FixedDegreeAdmitStock.action p).
Definition degree:=Nat.max padding (Nat.max(Nat.max(FixedDegreeQuote.stamp zj)(FixedDegreeQuote.stamp sj))
 (Nat.max(FixedDegreeQuote.stamp ij)(FixedDegreeQuote.stamp hj))).
Local Abbreviation d:=(numeral degree).
Definition origin:=RoundLogic.fields[SixCode.wire(z numbers);Quotation.labelled zj;SixCode.certificate zj;
 SixCode.wire(init p);Quotation.labelled ij;SixCode.certificate ij](fun _=>Zero).
Definition job {t A g}(j:judgment empty t A g)(h:FixedDegreeQuote.stamp j<=degree):
 FixedDegreeQuoteRoom.port(fun b=>FixedDegreeQuote.packet j degree b).
Proof. destruct(FixedDegreeQuote.at_degree j degree h)as [c go];exists(numeral c);exact go. Defined.
Definition aux (t:expr 0):FixedDegreeQuoteRoom.port(fun b=>extra b(SixCode.wire t)).
Proof. exists(Add(ArithmeticSerializationBounds.limit(SixCode.wire t))(RawServices.shift_fee(PassMachine.full t))).
 intros G b m fit;pose(r:=rawmodel _ _ m);pose(f:=fit 0 ltac:(cbn;auto)).
 exact(and_intro _ _ _ (RawServices.serialized _ _ _ _ r(RawServices.left _ _ _ _ f))
 (RawServices.issue(RawServices.shift(PassMachine.full t))G _ _ r(RawServices.right _ _ _ _ f))).
Defined.
Definition successor:FixedDegreeQuoteRoom.port(fun b=>FixedDegreeEmitNode.rows b d (SixCode.wire(s numbers))(Quotation.labelled sj)
 (SixCode.certificate sj)(arrow(dom numbers))(numeral 4)).
Proof.
 assert(sroom:FixedDegreeQuote.stamp sj<=degree)by(unfold degree;lia).
 refine(adapt (job sj sroom) _);intros G b M H.
 change(derives G(FixedDegreeEmitNode.rows b d (SixCode.wire(s numbers))(Quotation.labelled sj)
 (SixCode.certificate sj)(TypingProgram.prod(nc 3)(nc 3)(SixCode.wire(dom numbers))(SixCode.wire(ren fsucc(dom numbers))))(numeral 4)))in H.
 rewrite raised_wire in H;exact H.
Defined.
Definition begin:FixedDegreeQuoteRoom.port(fun b=>And(inputs p b d)(joint p b d origin)).
Proof.
 assert(zroom:FixedDegreeQuote.stamp zj<=degree)by(unfold degree;lia).
 assert(sroom:FixedDegreeQuote.stamp sj<=degree)by(unfold degree;lia).
 assert(iroom:FixedDegreeQuote.stamp ij<=degree)by(unfold degree;lia).
 assert(hroom:FixedDegreeQuote.stamp hj<=degree)by(unfold degree;lia).
 using_jobs constr:((job zj zroom,(aux(z numbers),(successor,(aux(s numbers),
 (job ij iroom,(aux(init p),(job hj hroom,(aux(FixedDegreeAdmitStock.step p),tt))))))))).
 unfold inputs,joint;repeat first[assumption|apply and_intro].
Defined.
End Source.
Print Assumptions begin.
