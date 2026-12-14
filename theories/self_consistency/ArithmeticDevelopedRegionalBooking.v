(** A signed booking supplies the physical observer and its whole time bound.
    The remaining purchases at a smaller firing concern copied operators and
    the keys issued to its body and argument. Both callers use this observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticDevelopedRegionalReturns ArithmeticDevelopedRegionalFiring ArithmeticDevelopedBookedOperand ArithmeticDevelopedBookedChart ArithmeticDevelopedClassifierSites ArithmeticDevelopedSweepPredecessor
 ArithmeticDevelopedHistoryClock ArithmeticUniformSweepInduction ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedSelectedOperandLookup.
Module ArithmeticDevelopedRegionalBooking.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticDevelopedRegionalFiring.ArithmeticDevelopedRegionalFiring.
Local Abbreviation fs:=(nat->term). Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Section Booking.
Variable P:ArithmeticRankedOccurrenceInduction.motive.
Local Notation A:=(clocked(fixed family)P).
Local Abbreviation previous e:=(line A(ArithmeticUniformSweepInduction.fixed e)(e 5)(e 10)(e 4)).
Local Abbreviation prefix:=ArithmeticDevelopedSweepPredecessor.prefix. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Definition purchases G (root : fs) := forall J f e old s r L C a h,
 let p := ArithmeticUniformSweepInduction.fixed e in let q := ArithmeticUniformSweepInduction.pass e in let d := e 4 in
 mv G J f -> (forall j, e j = rn f (root j)) ->
 derives J (previous e) -> derives J (prefix A e (source (Application old) s)) ->
 derives J (allowed P p q) -> site J A p q d (Application old) s (r 9) ->
 derives J (edges q old s r) -> derives J (call A p d old s r) ->
 frame J p old s d r L -> derives J (ArithmeticUniformSweepBetaSource.align s r) ->
 derives J (cert (worker p s r d) C a h) -> derives J (post p s r d a h) ->
 (requests (@needs_tree p d s r C a :: J) p L s r d C a *
  ArithmeticDevelopedRegionalReturns.issues J p (ArithmeticFusedOccurrenceCopyBetaEdge.tables p s r d C) s r)%type.

Lemma firing G root (buy:purchases G root):ArithmeticDevelopedClassifierSites.firing family P G root.
Proof.
 intros J f e v s r L C a h. cbv zeta.
 intros more coord past smaller permission site0 edge kids fr align copy actual.
 destruct(buy J f e v s r L C a h more coord past smaller permission site0 edge kids fr align copy actual)as[pay issued].
 pose(reply:=ArithmeticDevelopedRegionalReturns.reply_at_children J P (ArithmeticUniformSweepInduction.fixed e)
    (ArithmeticUniformSweepInduction.pass e)(e 4)v s r L C a h site0 kids fr copy actual issued).
 exact(selective site0 edge kids fr copy actual pay reply).
Qed.
Definition at_age G p q limit:=forall J f d,mv G J f->derives J(Le(Succ d)(rn f limit))->
 derives J(line A(ren f p)(rn f(q 0))(rn f(q 5))d)->purchases J(ArithmeticUniformSweepInduction.config(ren f p)(ren f q)d).
Theorem at_booking G p q d n y mark flag (booking:derives G(ArithmeticDevelopedBookedChart.booked p q d n y mark Zero flag))
 (permission:derives G(allowed P p q))(buy:at_age G p q d):derives G(line A p(q 0)(q 5)d).
Proof.
 pose(active:=and_left _ _ _ (and_right _ _ _ booking)).
 pose(enabled:=ArithmeticFusedOccurrenceCopyPolicy.permit G(fixed family)P p q(and_left _ _ _ (and_right _ _ _ active))permission(and_left _ _ _ booking)).
 eapply(ArithmeticDevelopedSweepPredecessor.histories G A p q d d);[exact(and_left _ _ _ active)|exact enabled| |apply ArithmeticOrderDeductions.reflexive].
 apply(ArithmeticDevelopedClassifierSites.constructors family P);intros J f age move time past.
 exact(firing _ _ (buy J f age move time past)).
Qed.
End Booking.
(** The original source supplies its account, the signed body and operand,
    the bounded substitution resources and both registered tables to each
    purchase. At the physical site the history and strict syntax prefix are
    available to justify these purchases. *)
Definition costs:=ArithmeticDevelopedBookedOperand.obligations_with
 (fun G P p q d=>at_age P G p q d) family.
Lemma original (work:costs):ArithmeticDevelopedBookedOperand.obligations family.
Proof.
 intros G e mid rem peak extra K pass table n D z A C c i cb y L body env time input source shape
   J f X move ready included declared H u Z P w base I U D0 V T oh th mark flag.
 cbn zeta;intros lift place certificate origin typed resources book permission tree.
 pose(physical:=work G e mid rem peak extra K pass table n D z A C c i cb y L body env time input source shape
   J f X move ready included declared H u Z P w base I U D0 V T oh th mark flag lift place certificate origin typed resources book permission tree).
 exact(at_booking _ _ _ _ _ _ _ _ _ book permission physical).
Qed.
Definition beta (paid:costs):=ArithmeticDevelopedBookedOperand.beta family included (original paid).
Definition application (paid:costs):=ArithmeticDevelopedBookedOperand.at_application family included (original paid).
End ArithmeticDevelopedRegionalBooking.
Print Assumptions ArithmeticDevelopedRegionalBooking.at_booking.
Print Assumptions ArithmeticDevelopedRegionalBooking.beta.
Print Assumptions ArithmeticDevelopedRegionalBooking.application.
