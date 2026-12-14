(** Two applications of a fixed guarded universal. The codomain can use
    either variable. The selected output is identified by its actual cut. *)
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticSerializationBounds ArithmeticSerializationStructural
 ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticSourceModelWitnesses.
From Pi1Limits Require Export FixedDegreeAdmitChoose FixedDegreeAdmitScope.
From ManuscriptArithmeticTerminal Require ObserverRows.
From ManuscriptHigherApplication Require BudgetShift.
Local Abbreviation stock:=FixedDegreeAdmitStock.stock.
Local Abbreviation wf:=SixCode.wire. Local Abbreviation lab:=Quotation.labelled. Local Abbreviation ky:=SixCode.certificate.
Local Abbreviation app:=TypingProgram.ap. Local Abbreviation row:=FixedDegreeEmitNode.rows.
Local Abbreviation K:=FixedDegreeEmitApply.key. Local Abbreviation bill:=FixedDegreeEmitApply.bill.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right. Local Abbreviation st:=subst_term.
Definition family P g (B:expr 2):=product 12 g(application(FixedDegreeAdmitStock.up P)(variable fzero))B.
Definition classifier p g B:=product 3 (ScopedEvaluation.rank 12 g)(dom(FixedDegreeAdmitStock.number p))(family(FixedDegreeAdmitStock.pred p)g B).
Lemma opening p g B x:image(PassMachine.full(family p g B))0 x=
 TypingProgram.prod(nc 12)(nc g)(guard(wf p)x)(image(PassMachine.full B)1 x).
Proof. unfold family,FixedDegreeAdmitStock.up;cbn [PassMachine.full PassMachine.tags image];
 rewrite full_ren,below by (intros i;inversion i);reflexivity. Qed.
Section Fixed.
Context (p:stock) (g:nat)(B:expr 2)(F:expr 0)
 (j:judgment empty F(classifier p g B)(ScopedEvaluation.rank 3(ScopedEvaluation.rank 12 g))).
Local Abbreviation c:=(ScopedEvaluation.rank 12 g). Local Abbreviation A:=(dom(FixedDegreeAdmitStock.number p)).
Local Abbreviation P:=(FixedDegreeAdmitStock.pred p). Local Abbreviation fam:=(family P g B).
Local Abbreviation headfee:=(FixedDegreeQuote.stamp j).
Local Abbreviation deg:=(FixedDegreeAdmitSeed.degree p headfee).
Local Abbreviation d:=(numeral deg).
Definition fixed_head:=FixedDegreeQuote.at_degree j deg (PeanoNat.Nat.le_max_l _ _).
Definition mid x:=image(PassMachine.full B)1 x.
Definition part x:=TypingProgram.prod(nc 12)(nc g)(guard(wf P)x)(mid x).
Definition firstkey(v:env):=K 3 c(wf A)(wf fam)(wf F)(ky j)(v 0)(v 2).
Definition lastkey(v:env):=K 12 g(guard(wf P)(v 0))(mid(v 0))(app(wf F)(v 0))(firstkey v)(v 3)(v 5).
Definition answer b v Y:=And(rawrow Substitute[Zero;v 0;wf fam;part(v 0)]b)
 (And(rawrow Substitute[Zero;v 3;mid(v 0);Y]b)
 (And(row b d(app(app(wf F)(v 0))(v 3))(app(app(lab j)(v 1))(v 4))(lastkey v)Y(numeral g))
 (extra b(app(app(wf F)(v 0))(v 3))))).
Definition prices (v:env)Y:=
 [numeral(projT1 fixed_head);ArithmeticSerializationBounds.limit(wf F);RawServices.shift_fee(PassMachine.full F);
 ArithmeticSerializationBounds.limit(v 0);FixedDegreeEmitOpen.room(PassMachine.full fam)0(v 0);
 FixedDegreeAdmitScope.fee(PassMachine.full B)1(v 0);
 RawServices.price(RawServices.natural 3);RawServices.price(RawServices.natural c);
 RawServices.price(RawServices.natural 12);RawServices.price(RawServices.natural g);
 RawServices.price(RawServices.maximum 4 c);RawServices.price(RawServices.maximum 13 g);
 bill 3 c d(wf A)(wf fam)(part(v 0))(wf F)(lab j)(ky j)(v 0)(v 1)(v 2);
 bill 12 g d(guard(wf P)(v 0))(mid(v 0))Y(app(wf F)(v 0))(app(lab j)(v 1))(firstkey v)(v 3)(v 4)(v 5)].
Definition cost v Y:=ObserverRows.sum(prices v Y).
Local Opaque RawServices.price AgreementScope.scope_width RawServices.shift_fee FixedDegreeEmitApply.bill.
Lemma write G b v Y (M:derives G(Bank.models b))(space:widths G b(cost v Y))
 (pair:derives G(joint p b d v))(cut:derives G(rawrow Substitute[Zero;v 3;mid(v 0);Y] b)):
 derives G(answer b v Y).
Proof.
 assert(pay:forall n,widths G b(nth n(prices v Y)Zero))by
 (intros n k h;eapply transitive;[apply ObserverRows.at_sum|apply space,h]).
 pose(r:=rawmodel _ _ M);pose(money:=fun n=>pay n 0 ltac:(cbn;auto)).
 pose(fn:=projT2 fixed_head G b M(pay 0)).
 assert(aux:derives G(extra b(wf F)))by
 (apply and_intro;[apply RawServices.serialized;[exact r|exact(money 1)]|exact(RawServices.issue(RawServices.shift(PassMachine.full F))_ _ _ r(money 2))]).
 pose(xa:=L _ _ _(R _ _ _ pair)).
 pose(xc:=ArithmeticSerializationStructural.certificate_code G _ _ _ r(money 3)(L _ _ _ xa)).
 pose proof(fill (PassMachine.full fam)0 eq_refl G _ _ (v 0) r(money 4)xc(R _ _ _ xa))as first;rewrite opening in first.
 pose(n3:=RawServices.issue(RawServices.natural 3)G _ _ r(money 6)).
 pose(nc0:=RawServices.issue(RawServices.natural c)G _ _ r(money 7)).
 pose(n12:=RawServices.issue(RawServices.natural 12)G _ _ r(money 8)).
 pose(ng:=RawServices.issue(RawServices.natural g)G _ _ r(money 9)).
 pose(mc:=RawServices.issue(RawServices.maximum 4 c)G _ _ r(money 10)).
 pose(mg:=RawServices.issue(RawServices.maximum 13 g)G _ _ r(money 11)).
 destruct(FixedDegreeEmitApply.write G b 3 c d(wf A)(wf fam)(part(v 0))(wf F)(lab j)(ky j)(v 0)(v 1)(v 2)
 M(pay 12)fn(L _ _ _ pair)aux xa n3 nc0 mc first)as [partial hx].
 destruct(FixedDegreeEmitApply.write G b 12 g d(guard(wf P)(v 0))(mid(v 0))Y _ _ _ (v 3)(v 4)(v 5)
 M(pay 13)partial(L _ _ _(R _ _ _(R _ _ _ pair)))hx(R _ _ _(R _ _ _(R _ _ _ pair)))n12 ng mg cut)as [out add].
 exact(and_intro _ _ _ first(and_intro _ _ _ cut(and_intro _ _ _ out add))).
Qed.
Lemma cost_sub v Y f:st f(cost v Y)=cost(mapped(st f)v)(st f Y).
Proof.
 unfold cost;rewrite sum_sub;apply f_equal;unfold prices;cbn [map].
 rewrite !ArithmeticCallSyntax.numeral_subst,!ArithmeticSerializationBounds.limit_subst,shift_sub,open_sub,fee_sub,!cap_sub,!max_sub,!charge_sub.
 unfold part,firstkey,guard,mid;repeat first[rewrite prod_sub|rewrite ap_sub|rewrite k_sub|rewrite image_sub|rewrite stationary_wire|rewrite label_sub|rewrite cert_sub|rewrite ArithmeticCallSyntax.numeral_subst];reflexivity.
Qed.
End Fixed.
Print Assumptions write.
