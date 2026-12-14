(** For a reducing substituent, reconstruct the original Substitute and
    ReadN records at any named digit. The source read fixes the value and
    bounds the new script. Body and classifier need independent scripts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourcePackets ArithmeticNeutralClassifierReadback ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticDevelopedOperandHistory ArithmeticDevelopedOperandRow ArithmeticDevelopedReadback ArithmeticDevelopedReadbackFixed ArithmeticGuardedSubstitutionSweep
 ArithmeticFusedMarkedCalleeHistory ArithmeticTypedSourceParallelContractum ArithmeticHereditaryNormalSyntax ArithmeticParallelPassBounds
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedSelectedProductFrame ArithmeticSelectedStampWitness ArithmeticFusedMarkedCallerReturn
 ArithmeticCapturedBetaEndpoint ArithmeticRankedLookupInterfaces ArithmeticFusedMarkedCalleeGrades ArithmeticCapturedLiteralEntry ArithmeticTypedEnvironmentSyntax ArithmeticDiscreteOrder.
Module ArithmeticFusedMarkedOperandHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation pass:=ArithmeticParallelPassObservation.frame. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation receipt P:=(ArithmeticNeutralClassifierReadback.pair
 (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sc_up:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation reads:=ArithmeticFusedMarkedCalleeHistory.reads.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation declaration:=ArithmeticFusedMarkedCalleeHistory.declaration. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation prepared:=ArithmeticFusedMarkedCalleeHistory.prepared. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.

Definition position q n x v len L j z:=And(hist(q 0)(q 5)n x v len L)(And(Le j len)(digit L (Succ(q 0))j z)).
Lemma position_ren q n x v len L j z f:rename_formula f(position q n x v len L j z)=position (ren f q)(rn f n)(rn f x)
 (rn f v)(rn f len)(rn f L)(rn f j)(rn f z).
Proof. unfold position;cbn [rename_formula];rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Definition bounded_reads G n z t u d Z:=forall J f M a c,mv G J f->derives J(conditions M)->derives J(Le c(rn f d))->
 derives J(receipt M (rn f n)(rn f z)(rn f t)(rn f u)a c)->derives J(rename_formula f Z).

Theorem at_digit G P q n t x v len L j z old d u Z
 (mp:derives G(conditions P))(fq:derives G(pass q))(sx:sc G n x)(st:sc G (Succ n)t)
 (before:derives G(receipt P n x t u old d))(at0:derives G(position q n x v len L j z))
 (use:bounded_reads G n z t u d Z):derives G Z.
Proof.
 eapply (ArithmeticDevelopedOperandHistory.at_digit G P true q (syntax_bound P)(syntax_table P)n t x old v len L d u j z Z
  mp fq sx st (original_model _ _ mp)(and_left _ _ _ before)(and_right _ _ _ before)(and_left _ _ _ at0)
  (and_left _ _ _ (and_right _ _ _ at0))(and_right _ _ _ (and_right _ _ _ at0))).
 intros J f Y w m my row.
 eapply (ArithmeticDevelopedOperandRow.open_row J (syntax_bound Y)(syntax_table Y)(normal_bound Y)(normal_table Y)true
   (rn f n)(rn f t)(rn f z)(rn f d)(rn f u)w _ row).
 intros K g a more _ _ sub cert.
 pose (Y1:=rename_parameters g Y). pose (fg:=fun k=>g(f k)).
 eapply (ArithmeticDevelopedReadback.open_result K (ArithmeticDevelopedReadbackFixed.tables (normal_bound Y1)(normal_table Y1))
   true (rn g(rn f n))a (rn g(rn f d))(rn g(rn f u)) _ cert).
 intros H h c last limit got. pose (Y2:=rename_parameters h Y1).
 pose (m1:=join _ _ _ _ _ m more). pose (all0:=join _ _ _ _ _ m1 last). pose (fgh:=fun k=>h(g(f k))).
 pose proof(more _ my) as my1;rewrite conditions_rename in my1.
 pose proof(last _ sub)as sub1;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in sub1;repeat rewrite rename_term_comp in sub1.
 change (derives H(read Y2 (rn h(rn g(rn f n)))(rn h a)c(rn h(rn g(rn f u))))) in got.
 unfold Y2,Y1 in got;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in got.
 repeat rewrite rename_term_comp in limit. rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(last _ my1)as mm;rewrite conditions_rename,ArithmeticCapturedBetaEndpoint.model_comp in mm.
 apply (use H fgh (rename_parameters (fun k=>h(g k)) Y)(rn h a)c all0 mm limit).
 apply and_intro;[exact sub1|exact got].
Qed.

Theorem physical G P p q n t x v len L j z u stop steps Z
 (mp:derives G(conditions P))(fp:derives G(pass p))(fq:derives G(pass q))(sx:sc G n x)(st:sc G (Succ n)t)
 (nu:derives G(nf P n u))(firing:derives G(next p n t x stop steps u))(at0:derives G(position q n x v len L j z))
 (use:reads G n z t u Z):derives G Z.
Proof.
 eapply (ArithmeticFusedMarkedCalleeHistory.selected G P p n x t u stop steps Z mp fp nu sx st firing).
 intros J f M a d m mm pair.
 eapply (at_digit J M (ren f q)(rn f n)(rn f t)(rn f x)(rn f v)(rn f len)(rn f L)(rn f j)(rn f z)a d(rn f u)_
   mm ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)(sc_up _ _ _ _ _ m sx)(sc_up _ _ _ _ _ m st)
   pair ltac:(lift m at0 position_ren)).
 intros K g Y w c more my _ rd. repeat rewrite rename_term_comp in rd. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 exact (use K _ Y w c (join _ _ _ _ _ m more) my rd).
Qed.

Theorem prepare G O K Y C p r q s t x v len L j stop1 steps1 stop2 steps2 Z
 (mo:derives G(conditions O))(mk:derives G(conditions K))(my:derives G(conditions Y))(mc:derives G(conditions C))
 (source:derives G(declaration O s t))(arg:derives G(typed K(s 0)(s 1)(s 2)(s 3)))
 (fp:derives G(pass p))(fr:derives G(pass r))(fq:derives G(pass q))(sx:sc G(s 0)x)(st:sc G(Succ(s 0))t)(sb:sc G(Succ(s 0))(s 4))
 (nu:derives G(nf Y(s 0)(s 5)))(nz:derives G(nf C(s 0)(s 6)))
 (body:derives G(next p(s 0)t x stop1 steps1(s 5)))(classifier:derives G(next r(s 0)(s 4)x stop2 steps2(s 6)))
 (at0:derives G(position q(s 0)x v len L j(s 2)))(use:prepared G s t Z):derives G Z.
Proof.
 eapply (physical G Y p q (s 0)t x v len L j(s 2)(s 5)stop1 steps1 Z my fp fq sx st nu body at0).
 intros J f A a d m ma ra.
 eapply (physical J (rename_parameters f C)(ren f r)(ren f q)(rn f(s 0))(rn f(s 4))(rn f x)(rn f v)
   (rn f len)(rn f L)(rn f j)(rn f(s 2))(rn f(s 6))(rn f stop2)(rn f steps2)_
   ltac:(lift m mc conditions_rename) ltac:(lift m fr ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)(sc_up _ _ _ _ _ m sx)(sc_up _ _ _ _ _ m sb)
   ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename) ltac:(lift m classifier ArithmeticTypedSourceParallelContractum.next_rename)
   ltac:(lift m at0 position_ren)).
 intros H g B b e more mb rb;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun k=>g(f k)). pose (both:=join _ _ _ _ _ m more).
 pose proof(more _ ra) as left;rewrite ArithmeticNeutralClassifierReadback.pair_ren in left;repeat rewrite rename_term_comp in left;repeat rewrite rename_term_comp in rb.
 exact (ArithmeticFusedMarkedCalleeHistory.from_reads H (rename_parameters fg O)(rename_parameters fg K)(rename_parameters g A)B
    (act fg s)(rn fg t)(rn g a)(rn g d)b e _ ltac:(lift both mo conditions_rename) ltac:(lift both mk conditions_rename)
    ltac:(lift more ma conditions_rename) mb ltac:(lift both source ArithmeticFusedMarkedCalleeHistory.declaration_ren)
    ltac:(lift both arg ArithmeticFusedCompactVariableOrigin.typed_ren) left rb
    (ArithmeticFusedMarkedCalleeHistory.prepared_up _ _ _ _ _ _ both use)).
Qed.
End ArithmeticFusedMarkedOperandHistory.
Print Assumptions ArithmeticFusedMarkedOperandHistory.at_digit.
Print Assumptions ArithmeticFusedMarkedOperandHistory.physical.
Print Assumptions ArithmeticFusedMarkedOperandHistory.prepare.
