(** Bounded object induction for the common numeral/admission state. *)
From PTSrk.SelfConsistency Require Import ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallSyntax
 ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptHigherApplication Require BudgetShift.
From ManuscriptArithmeticEquations Require AgreementOriginalInputs.
From Pi1Limits Require Export FixedDegreeQuoteNumeral FixedDegreeAdmitLoop.
Local Abbreviation rn:=rename_term.
Local Abbreviation wf:=SixCode.wire.
Local Opaque stages toll.
Section Fixed.
Variable p:FixedDegreeAdmitStock.stock.
Variable padding:nat.
Local Abbreviation z:=(FixedDegreeAdmitSeed.origin p).
Local Abbreviation stat:=(FixedDegreeAdmitGrowth.static p).
Local Abbreviation d:=(numeral(FixedDegreeAdmitSeed.degree p padding)).
Definition initials:=[z 0;z 1;z 2;z 3;z 4;z 5].
Definition base:=Add(padded stat)(padded initials).
Definition digits:=FixedDegreeEmitGrowth.size stages base.
Definition parameters N (b:env):=RoundLogic.fields[N;digits N;z 0;wf(s(FixedDegreeAdmitStock.number p));base]b.
Definition result N b:=RoundChain.state edge(FixedDegreeAdmitState.label p padding)N(parameters N b).
Lemma app_ren h u f:rn f(TypingProgram.ap h u)=TypingProgram.ap(rn f h)(rn f u). Proof. reflexivity. Qed.
Lemma begin_stable:stable(fun b=>And(inputs p b d)(joint p b d z)).
Proof.
 intro b;unfold shift_formula,inputs,joint;cbn [rename_formula];rewrite !rows_ren,!extra_ren,arrow_ren.
 unfold guard;rewrite app_ren.
 unfold FixedDegreeAdmitSeed.origin;cbn [RoundLogic.fields nth].
 unfold Quotation.labelled,SixCode.wire;repeat rewrite AgreementOriginalInputs.literal_ren;
 rewrite !ArithmeticCallSyntax.numeral_rename;repeat rewrite (closed_action _ (BudgetShift.certificate _ _ _ _ _ _) S).
 reflexivity.
Qed.
Definition seed:=fixed(FixedDegreeAdmitSeed.begin p padding)begin_stable.
Definition room N:=Add(numeral(projT1 seed))(ceiling p padding(digits N)).
Theorem emit G N b (M:derives G(Bank.models b))(space:widths G b(room N)):derives G(result N b).
Proof.
 pose(e:=parameters N b).
 assert(seedfit:widths G b(numeral(projT1 seed)))by(intros j h;exact(RawServices.left _ _ _ _(space j h))).
 pose(pk:=projT2 seed G b M seedfit).
 assert(r:funding p padding G e).
 { constructor.
   - exact M.
   - exact(and_left _ _ _ pk).
   - eapply transitive;[apply (five G stat)|apply ArithmeticAdditionCancellation.extend_right].
   - intro j;apply ArithmeticCallEnvelope.enlarge with(padded stat);[apply ArithmeticAdditionCancellation.extend_right|apply initial].
   - apply reflexive.
   - intros j h;exact(RawServices.right _ _ _ _(space j h)).
   - reflexivity. }
 assert(zf:forall j,j<6->derives G(FixedDegreeEmitGrowth.fits stages base Zero(z j))).
 { intros j hj;apply FixedDegreeEmitGrowth.begin;apply ArithmeticCallEnvelope.enlarge with(padded initials);
   [apply ArithmeticDigitBounds.extend_left|].
   pose proof(initial G initials j)as H;destruct j as [|[|[|[|[|[|j]]]]]];try lia;exact H. }
 pose(zvis:=fun j hj=>FixedDegreeAdmitLoop.see p padding G e Zero _ r(zero _ _)(zf j hj)).
 apply(FixedDegreeEmitLoop.run G (funding p padding)edge(FixedDegreeAdmitState.label p padding)e ltac:(constructor)
 (FixedDegreeAdmitState.small p padding)(moving p padding)(FixedDegreeAdmitLoop.step p padding)r).
 - exact(zvis 0 ltac:(lia)).
 - apply(FixedDegreeAdmitState.put p padding G e Zero z zvis).
   exact(and_intro _ _ _ (pack _ _ zf)(and_right _ _ _ pk)).
Qed.
Definition read G N b Z (ok:derives G(result N b))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall K g,ArithmeticSourceModelWitnesses.extends J K g->
 forall T v,let ee:=mapped(rn g)(mapped(rn f)(parameters N b)) in
 derives K(intact edge T(ee 1)(ee 2)(ee 0)(v 0)ee)->
 (forall j,j<6->derives K(Le(v j)(ee 1)))->
 derives K(joint p(banks ee)d v)->derives K(rename_formula g(rename_formula f Z))):derives G Z.
Proof.
 eapply(RoundChain.read_state _ _ _ _ _ _ ok);intros J f mf T x state.

 pose(path:=and_left _ _ _(and_right _ _ _ state)).
 eapply(FixedDegreeAdmitState.read p padding _ _ _ _ _ (and_right _ _ _(and_right _ _ _ state))).
 intros K g mg a b1 c l k acc.
 pose(v:=regs(rn g x)a b1 c l k).
 pose(ee:=mapped(rn g)(mapped(rn f)(parameters N b))).
 apply(use J f mf K g mg(rn g T)v).
 - pose proof(mg _ path)as H;unfold intact in H;cbn [rename_formula]in H;
   rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,RoundPath.rows_ren in H;exact H.
 - intros j hj;pose proof(FixedDegreeEmitGrowth.see _ _ _ _ _(slot _ _ j(and_left _ _ _ acc)hj))as money.
   change(derives K(Le(v j)(rn g(rn f(digits N))))).
   unfold digits;rewrite !size_ren;exact money.
 - exact(and_right _ _ _ acc).
Defined.
End Fixed.
Definition compile:=emit FixedDegreeAdmitSelect.constants.
Print Assumptions compile.
Print Assumptions read.
