From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution
 ArithmeticRawSubstitutionModelSyntax ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticAffineIterationEnvelope ArithmeticPolynomialTermEnvelope.
From ManuscriptRoundPropagation Require Actions.
From ManuscriptArithmeticEquations Require AgreementOriginalInputs.
From Pi1Limits Require Export FixedDegreeAdmitUse.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cap:=FixedDegreeAdmitCancel.room.
Local Abbreviation upper:=ArithmeticTermTowerBounds.iterate.
Local Opaque stages toll ArithmeticRawSubstitutionModelSyntax.target.
Lemma joint_ren p b d v f:rename_formula f(joint p b d v)=joint p(mapped(rn f)b)(rn f d)(mapped(rn f)v).
Proof. unfold joint;cbn [rename_formula];rewrite !rows_ren,!extra_ren;unfold guard;rewrite app_ren;unfold SixCode.wire;
 rewrite !AgreementOriginalInputs.literal_ren,!ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Section Fixed.
Context (p:FixedDegreeAdmitStock.stock)(g:nat)(B:expr 2)(F:expr 0)
 (j:judgment empty F(classifier p g B)(ScopedEvaluation.rank 3(ScopedEvaluation.rank 12 g))).
Local Abbreviation pad:=(FixedDegreeQuote.stamp j).
Local Abbreviation d:=(numeral(FixedDegreeAdmitSeed.degree p pad)).
Local Abbreviation bill:=(FixedDegreeAdmitUse.cost p g B F j).
Local Abbreviation out:=(FixedDegreeAdmitUse.answer p g B F j).
Definition scale V:=Add V(mid B V).
Definition bound V:=cap(scale V).
Definition matrix:=bill(fun n=>Var(S n))(Var 0).
Definition height:=ArithmeticTermTowerBounds.height matrix.
Definition fee V:=Add(bound V)(upper height(Add V(bound V))).
Lemma fee_ren V f:rn f(fee V)=fee(rn f V).
Proof. unfold fee,bound,scale,mid;cbn [rename_term];rewrite !cap_ren,ArithmeticTermTowerBounds.iterate_rename;
 cbn [rename_term];rewrite ?cap_ren;cbn [rename_term];rewrite !image_ren;reflexivity. Qed.
Lemma paid G b V v Y (money:widths G b(fee V))(w:forall i,derives G(Le(v i)V))(fy:derives G(Le Y(bound V))):
 widths G b(bill v Y).
Proof.
 pose(env:=fun n=>match n with 0=>Y|S k=>v k end).
 assert(fit:forall i,derives G(Le(env i)(Add V(bound V)))).
 { intros [|i];eapply transitive;[exact fy|apply ArithmeticDigitBounds.extend_left|exact(w i)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof(ArithmeticTermTowerBounds.expression_bound matrix G env _ fit)as H;unfold matrix in H at 1.
 rewrite FixedDegreeAdmitUse.cost_sub in H;intros i hi;eapply transitive;[exact H|exact(RawServices.right _ _ _ _(money i hi))].
Qed.
Definition at_rows G b V v Z (M:derives G(Bank.models b))(money:widths G b(fee V))
 (w:forall i,derives G(Le(v i)V))(old:derives G(joint p b d v))
 (use:forall J f,mv G J f->forall Y,derives J(Le Y(bound(rn f V)))->
 derives J(out(mapped(rn f)b)(mapped(rn f)v)Y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(r:=rawmodel _ _ M);pose(t:=mid B(v 0)).
 assert(fee0:widths G b(bill v Zero))by(apply(paid _ _ _ _ _ money w);apply zero).
 pose(scfee:=transitive _ _ _ _ (ObserverRows.at_sum (prices p g B F j v Zero)5 G)(fee0 0 ltac:(cbn;auto))).
 pose(sc:=FixedDegreeAdmitScope.certify(PassMachine.full B)1 eq_refl G _ _ (v 0)r scfee(and_left _ _ _(and_left _ _ _ old))).
 pose(urow:=and_left _ _ _(and_right _ _ _(and_right _ _ _ old))).
 assert(ub:derives G(Le(v 3)(scale V)))by(eapply transitive;[exact(w 3)|apply ArithmeticAdditionCancellation.extend_right]).
 assert(tb:derives G(Le t(scale V)))by(eapply transitive;[apply image_mono,w|apply ArithmeticDigitBounds.extend_left]).
 pose(sel:=from_scopes G _ _ (scale V)(v 3)t r(RawServices.left _ _ _ _(money 0 ltac:(cbn;auto)))ub tb(and_left _ _ _ urow)sc).
 eapply ex_elim;[exact sel|].
 match goal with |-derives (?A::?ctx) _ => pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(hyp:=here ctx A);pose(J:=A::ctx) end.
 apply(use _ S m(Var 0)).
 - pose proof(and_left _ _ _ hyp)as lim.
   change(derives J (Le(Var 0)(shift_term(bound V))))in lim;unfold shift_term,bound,scale,mid in lim;
   rewrite cap_ren in lim;cbn [rename_term]in lim;rewrite image_ren in lim;exact lim.
 - apply(FixedDegreeAdmitUse.write p g B F j).
   + pose proof(m _ M)as q;rewrite Actions.models_ren in q;exact q.
   + apply (paid _ _ (rn S V)).
     * intros i hi;pose proof(m _ (money i hi))as q;cbn [rename_formula]in q;rewrite fee_ren in q;exact q.
     * intro i;exact(m _ (w i)).
     * pose proof(and_left _ _ _ hyp)as lim.
       change(derives J (Le(Var 0)(shift_term(bound V))))in lim;unfold shift_term,bound,scale,mid in lim;
       rewrite cap_ren in lim;cbn [rename_term]in lim;rewrite image_ren in lim;exact lim.
   + pose proof(m _ old)as q;rewrite joint_ren,ArithmeticCallSyntax.numeral_rename in q;exact q.
   + pose proof(and_right _ _ _ hyp)as q.
     change(derives J (rawrow Substitute[Zero;shift_term(v 3);shift_term(mid B(v 0));Var 0](mapped shift_term b)))in q.
     unfold shift_term,mid in q;rewrite image_ren in q;exact q.
Defined.
Definition room N:=Add(FixedDegreeAdmit.room p pad N)(fee(FixedDegreeAdmit.digits p N)).
Theorem source G b N Z (M:derives G(Bank.models b))(money:widths G b(room N))
 (use:forall J f,mv G J f->forall K h,mv J K h->forall D k,mv K D k->forall T v Y,
 let e:=mapped(rn k)(mapped(rn h)(mapped(rn f)(FixedDegreeAdmit.parameters p N b)))in
 derives D(intact edge T(e 1)(e 2)(e 0)(v 0)e)->
 derives D(joint p(banks e)d v)->derives D(out(banks e)v Y)->derives D(rename_formula k(rename_formula h(rename_formula f Z)))):derives G Z.
Proof.
 pose(joint0:=FixedDegreeAdmit.emit p pad G N b M(fun i hi=>RawServices.left _ _ _ _(money i hi))).
 eapply(FixedDegreeAdmit.read p pad _ _ _ _ joint0);intros J f mf K h mh T v e path bounds joint1.
 pose(w:=regs(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)).
 assert(all:forall i,derives K(Le(w i)(e 1)))by(intros [|[|[|[|[|[|i]]]]]];first[apply(bounds 0)|apply(bounds 1)|apply(bounds 2)|apply(bounds 3)|apply(bounds 4)|apply(bounds 5)];lia).
 assert(models:derives K(Bank.models(banks e))).
 { pose proof(mf _ M)as q;rewrite Actions.models_ren in q;pose proof(mh _ q)as z;rewrite Actions.models_ren in z;exact z. }
 refine(at_rows K (banks e)(e 1)w _ models _ all joint1 _).
 2:{ intros D k mk Y yb result0;apply(use J f mf K h mh D k mk(rn k T)(mapped(rn k)w)Y).
     - pose proof(mk _ path)as H;unfold intact in H;cbn [rename_formula]in H;rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,RoundPath.rows_ren in H;exact H.
     - pose proof(mk _ joint1)as H;rewrite joint_ren,ArithmeticCallSyntax.numeral_rename in H;exact H.
     - exact result0. }
 intros i hi;pose(z:=RawServices.right _ _ _ _(money i hi)).
 pose proof(mh _ (mf _ z))as H;cbn [rename_formula]in H;rewrite !fee_ren in H;exact H.
Qed.
End Fixed.
Print Assumptions source.
