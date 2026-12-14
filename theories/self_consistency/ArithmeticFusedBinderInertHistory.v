(** A variable spine at any actual digit remains variable-headed at the
    end of the same greedy history. No normal endpoint or read is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalHistoryNodeSyntax ArithmeticNormalHistoryTraversal ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCallBounds
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedBinderInertSweep.
Module ArithmeticFusedBinderInertHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Definition point W L len D z i x:=Imp(Le i len)(Imp(digit L(Succ W)i x)(Imp(inert D x)(inert D z))).
Definition line W L len D z i:=BAll(Exp(Succ W))(point(shift_term W)(shift_term L)(shift_term len)(shift_term D)(shift_term z)(shift_term i)(Var 0)).
Definition property W L len D z:=line(shift_term W)(shift_term L)(shift_term len)(shift_term D)(shift_term z)(Var 0).
Lemma point_ren W L len D z i x f:rename_formula f(point W L len D z i x)=point(rn f W)(rn f L)(rn f len)(rn f D)(rn f z)(rn f i)(rn f x).
Proof. unfold point;cbn[rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,!ArithmeticFusedOccurrenceCopySpineClosed.inert_ren;reflexivity. Qed.
Lemma point_sub W L len D z i x f:subst_formula f(point W L len D z i x)=point(st f W)(st f L)(st f len)(st f D)(st f z)(st f i)(st f x).
Proof. unfold point;cbn[subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,!ArithmeticFusedOccurrenceCopySpineClosed.inert_sub;reflexivity. Qed.
Lemma line_ren W L len D z i f:rename_formula f(line W L len D z i)=line(rn f W)(rn f L)(rn f len)(rn f D)(rn f z)(rn f i).
Proof. unfold line,BAll;cbn[rename_formula rename_term];rewrite point_ren,!rename_shift;reflexivity. Qed.
Lemma line_sub W L len D z i f:subst_formula f(line W L len D z i)=line(st f W)(st f L)(st f len)(st f D)(st f z)(st f i).
Proof. unfold line,BAll;cbn[subst_formula subst_term];rewrite point_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Definition use G W L len D z i x (row:derives G(line W L len D z i))(index:derives G(Le i len))(at_x:derives G(digit L(Succ W)i x))(sp:derives G(inert D x)):derives G(inert D z).
Proof.
 pose proof(all_elim G _ x row)as h;unfold inst in h;cbn[subst_formula subst_term replace_zero]in h;rewrite point_sub,!instantiate_shift_term in h.
 pose(bound:=ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ at_x).
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h bound)index)at_x)sp).
Qed.
Definition intro G W L len D z i (go:forall J f x,mv G J f->derives J(Le(rn f i)(rn f len))->derives J(digit(rn f L)(Succ(rn f W))(rn f i)x)->
 derives J(inert(rn f D)x)->derives J(inert(rn f D)(rn f z))):derives G(line W L len D z i).
Proof. apply all_intro;do 4 apply imp_intro;eapply(go _ S(Var 0));[intros Y h;do 4 apply under;apply renaming;exact h|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Theorem suffix G p n t z len L D i x (pm:derives G(frame p))(size:derives G(Le(radius p)D))(history:derives G(hist(p 0)(p 5)n t z len L))
 (pos:derives G(Le i len))(at_x:derives G(digit L(Succ(p 0))i x))(sp:derives G(inert D x)):derives G(inert D z).
Proof.
 assert(rows:derives G(All(property(p 0)L len D z))).
 { apply ArithmeticOrderDeductions.induct.
   - unfold property,line,point;repeat first[apply ArithmeticFusedOccurrenceCopySpineClosed.inert_bounded|apply ArithmeticBoundedDigits.digit_bounded|apply bounded_all|apply bounded_imp|constructor].
   - unfold inst,property;rewrite line_sub,!instantiate_shift_term;apply intro;intros J f y m _ dy sy.
     pose proof(m _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ history))as end0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in end0.
     eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact dy|exact end0]|exact sy].
   - unfold property at 2;rewrite line_sub,!ArithmeticOrderDeductions.next_shift.
     apply all_intro,imp_intro,intro;intros J f y more inside here_y sy.
     pose(g:=fun j=>f(S j)). assert(m:mv G J g)by(intros F h;unfold g;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply more,under,renaming;exact h).
     pose proof(more _ (here _ _))as prior.
     change(derives J(rename_formula f(line(shift_term(p 0))(shift_term L)(shift_term len)(shift_term D)(shift_term z)(Var 0))))in prior.
     rewrite line_ren in prior;unfold shift_term in prior;repeat rewrite rename_term_comp in prior.
     unfold shift_term in inside,here_y,sy|-*;cbn[rename_term]in inside,here_y;repeat rewrite rename_term_comp in inside,here_y,sy|-*.
     change(derives J(digit(rn g L)(Succ(rn f(rn S(p 0))))(Succ(rn f(Var 0)))y))in here_y;rewrite rename_term_comp in here_y.
     pose proof(m _ history)as path;rewrite ArithmeticNormalHistorySyntax.history_rename in path.
     pose(c:=ArithmeticParallelHistoryInvariantSyntax.Config(rn g(p 0))(rn g(p 5))(rn g n)(rn g L)(rn g len)(rn g z)(ArithmeticParallelHistoryInvariantSyntax.Pinned Zero)).
     eapply(ArithmeticParallelHistoryInvariant.open_previous J c(rn f(Var 0))y _ inside(ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ path)here_y).
     intros K h move next d pass;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
     replace(rn f(rn S z))with(rn g z)by(unfold g;rewrite (rename_term_comp z f S);reflexivity).
     pose proof(move _ prior)as prev;rewrite line_ren in prev.
     eapply(use K _ _ _ _ _ _ next prev);[eapply ArithmeticCallBounds.forget_successor;exact(move _ inside)|exact d|].
     eapply(ArithmeticFusedBinderInertSweep.move K _ (ren h(ren g p))(rn h(rn g n))(rn h y)next).
     + pose proof(m _ pm)as p1;rewrite ArithmeticParallelPassObservation.frame_rename in p1;lift move p1 ArithmeticParallelPassObservation.frame_rename.
     + exact(move _ (m _ size)).
     + apply or_right;exact pass.
     + lift move sy ArithmeticFusedOccurrenceCopySpineClosed.inert_ren. }
 pose proof(all_elim G _ i rows)as h;unfold inst,property in h;rewrite line_sub,!instantiate_shift_term in h;exact(use _ _ _ _ _ _ _ _ h pos at_x sp).
Qed.
End ArithmeticFusedBinderInertHistory.
Print Assumptions ArithmeticFusedBinderInertHistory.suffix.
