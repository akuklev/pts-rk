From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticPairEnvelope ArithmeticAffineIterationEnvelope
 ArithmeticPolynomialTermEnvelope ArithmeticCallSyntax ArithmeticSourceModelWitnesses ArithmeticCallBounds.
From ManuscriptRoundPropagation Require Actions.
From ManuscriptHigherApplication Require BudgetShift.
From ManuscriptArithmeticEquations Require AgreementOriginalInputs.
From Pi1Limits Require Export FixedDegreeAdmitState.
Local Abbreviation rn:=rename_term.
Local Abbreviation size:=(FixedDegreeEmitGrowth.size stages).
Local Abbreviation fits:=(FixedDegreeEmitGrowth.fits stages).
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Local Opaque stages.
Lemma size_ren b i f:rn f(size b i)=size(rn f b)(rn f i).
Proof. generalize stages;intro k;unfold FixedDegreeEmitGrowth.size,logsize;cbn [rename_term];rewrite ArithmeticAffineIterationEnvelope.value_rename;
 unfold rate,ArithmeticPolynomialTermEnvelope.affine_rate;rewrite !ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Section Fixed.
Variable p:FixedDegreeAdmitStock.stock.
Variable padding:nat.
Local Abbreviation d:=(numeral(FixedDegreeAdmitSeed.degree p padding)).
Local Abbreviation head:=(SixCode.wire(s(FixedDegreeAdmitStock.number p))).
Definition ceiling V:=ArithmeticTermTowerBounds.iterate(toll p d)V.
Local Opaque toll.
Record funding G (e:env):Type:=Funds{
 store:derives G(Bank.models(banks e)); heads:derives G(inputs p(banks e)d);
 minimum:small_base G(e 4);
 fixed_fields:forall j,derives G(ArithmeticPairEnvelope.envelope(e 4)(nth j(FixedDegreeAdmitGrowth.static p)Zero));
 maximum:derives G(Le(size(e 4)(e 0))(e 1)); capacity:widths G(banks e)(ceiling(e 1));
 fn:e 3=head}.
Lemma stock_ren j f:rn f(nth j(FixedDegreeAdmitGrowth.static p)Zero)=nth j(FixedDegreeAdmitGrowth.static p)Zero.
Proof. destruct j as [|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]];
 first[apply AgreementOriginalInputs.literal_ren|apply closed_action,BudgetShift.certificate|destruct j;reflexivity]. Qed.
Lemma moving:FixedDegreeEmitLoop.carry funding.
Proof. intros G J f mv e [M H m c b cap eq];constructor.
 - pose proof(mv _ M)as z;rewrite Actions.models_ren in z;exact z.
 - pose proof(mv _ H)as z;unfold inputs in *;cbn [rename_formula]in z;rewrite !rows_ren,!extra_ren,arrow_ren in z.
   unfold Quotation.labelled,SixCode.wire in z;rewrite !AgreementOriginalInputs.literal_ren,!ArithmeticCallSyntax.numeral_rename in z.
   repeat rewrite (closed_action _ (BudgetShift.certificate _ _ _ _ _ _) f) in z;exact z.
 - exact(mv _ m).
 - intro j;pose proof(mv _ (c j))as z;unfold ArithmeticPairEnvelope.envelope in z;cbn [rename_formula rename_term]in z;rewrite stock_ren in z;exact z.
 - pose proof(mv _ b)as z;cbn [rename_formula]in z;rewrite size_ren in z;exact z.
 - intros j hj;pose proof(mv _ (cap j hj))as z;cbn [rename_formula]in z;unfold ceiling in z;rewrite ArithmeticTermTowerBounds.iterate_rename in z;exact z.
 - change(rn f(e 3)=head);rewrite eq;apply AgreementOriginalInputs.literal_ren.
Qed.
Lemma see G e i t(F:funding G e)(le:derives G(Le i(e 0)))(ok:derives G(fits(e 4)i t)):derives G(Le t(e 1)).
Proof. eapply transitive;[apply FixedDegreeEmitGrowth.see,ok|eapply transitive;[apply FixedDegreeEmitGrowth.mono,le|apply(maximum _ _ F)]]. Qed.
Lemma step:FixedDegreeEmitLoop.step_rule funding edge(FixedDegreeAdmitState.label p padding).
Proof.
 intros G e i x Z F le has use;eapply(FixedDegreeAdmitState.read p padding _ _ _ _ _ has).
 intros J f mv a b c l k ok.
 pose(ee:=mapped(rn f)e);pose(r:=moving _ _ _ mv _ F).
 pose(v:=regs(rn f x)a b c l k);pose(ii:=rn f i).
 change(derives J(FixedDegreeAdmitState.live p padding ee ii v))in ok.
 assert(up:derives J(Le(Succ ii)(ee 0)))by exact(mv _ le).
 pose(prev:=ArithmeticCallBounds.forget_successor _ _ _ up).
 pose(pr:=fun j hj=>slot J _ j (L _ _ _ ok) hj).
 assert(B:forall j,derives J(Le(v j)(ee 1))).
 { intros [|[|[|[|[|[|j]]]]]];apply(see _ _ _ _ r prev);first[apply(pr 0)|apply(pr 1)|apply(pr 2)|apply(pr 3)|apply(pr 4)|apply(pr 5)];lia. }
 assert(C:widths J(banks ee)(cost p d v)).
 { intros j hj;eapply transitive;[eapply pay;[apply ArithmeticCallSyntax.numeral_subst|exact B]|exact(capacity _ _ r j hj)]. }
 pose(next:=FixedDegreeAdmitStep.write p J _ _ _ (store _ _ r) C (heads _ _ r)(R _ _ _ ok)).
 pose(fit:=update J p (ee 4)ii v (minimum _ _ r)(fixed_fields _ _ r)pr).
 pose(new:=FixedDegreeAdmitStep.advance p v).
 apply(use J f mv(new 0)).
 - exact(see _ _ _ _ r up(fit 0)).
 - rewrite edge_exact;change(derives J(Eq(new 0)(TypingProgram.ap(ee 3)(v 0))));pose proof(fn _ _ r)as eq;change(ee 3=head)in eq;rewrite eq;apply eq_reflexivity.
 - apply(FixedDegreeAdmitState.put p padding J ee(Succ ii)new);[intros j hj;apply(see _ _ _ _ r up(fit j))|].
   exact(and_intro _ _ _ (pack _ _ (fun j _=>fit j))next).
Qed.
End Fixed.
Print Assumptions step.
