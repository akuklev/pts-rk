(** The marks and the cap belong to the same six-rule key that writes
    the original classifier. Both pass wires have explicit numerical bounds. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Bounds Rank.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallSyntax ReadbackTreeCodeEnvelope.
From ManuscriptElaborationCost Require Import TaggedPrice.
From ManuscriptPricedSubstitution Require Import Certificate Serialization WrittenSize.
From Interpretation_of_R Require Import DirectRKernel.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import FixedDegreeQuoteRoom FixedDegreeQuoteTyping FixedDegreeQuoteCap FixedDegreeQuote
 FixedDegreeQuoteRanks GroundDegreeSkeleton GroundDegreeElaboration GroundDegree GroundDegreeMarks GroundDegreeShape
 GroundDegreeBoundedRealizer GroundDegreeBoundedSize GroundDegreeBoundedResult GroundDegreeCounter
 GroundDegreeWireSize GroundDegreeRawFamilies GroundDegreeObservation GroundDegreeChallenge.
Import Codes RankEstimate.
Unset Implicit Arguments.

Lemma same_degree {n} (m:marked n):FixedDegreeQuoteCap.degree m=lambda_max m.
Proof. induction m;cbn [FixedDegreeQuoteCap.degree lambda_max];congruence. Qed.

Lemma syntax_span n G t m (lab:@GroundDegreeMarks.labels n G t m):forall d,
 inside G t d->maxRankLiteral t<=d->span(ActiveLabels.subject m)<=(32+2*d)*nodes t.
Proof.
 induction lab;intros d lim lit;cbn [span ActiveLabels.subject nodes maxRankLiteral inside] in *;try lia.
 - destruct lim as [cap [ll rr]];pose proof(cap _ (DirectRKernel.Core.tPi H H0)).
   specialize(IHlab1 d ll ltac:(lia));specialize(IHlab2 d rr ltac:(lia));rewrite Nat.mul_succ_r,Nat.mul_add_distr_l;lia.
 - destruct lim as [_ [ll rr]];specialize(IHlab1 d ll ltac:(lia));specialize(IHlab2 d rr ltac:(lia));
   rewrite Nat.mul_succ_r,Nat.mul_add_distr_l;lia.
 - destruct lim as [_ [ll rr]];specialize(IHlab1 d ll ltac:(lia));specialize(IHlab2 d rr ltac:(lia));
   rewrite Nat.mul_succ_r,Nat.mul_add_distr_l;lia.
Qed.
Definition key_limit d size fields:=WrittenSize.limit 0 (2*size*(32+2*d+2*((32+2*d)*size)+fields)).
Definition receipt (t T:Term nat 0) d size :=
 exists (a:FixedDegreeQuote.argument t T) (room:nat),
 let j:=FixedDegreeQuote.six _ _ a in let m:=ActiveLabels.select j in
 GroundDegreeMarks.labels ε t m /\ FixedDegreeQuote.stamp j<=d /\
 levels j<=d /\ instructions j<=2*size /\
 ArithmeticTreeCodes.encode(Serialization.written j)<key_limit d size (hidden j) /\
 volume m<=GroundDegreeWireSize.budget d size /\
 let bound:=ReadbackTreeCodeEnvelope.envelope(GroundDegreeWireSize.budget d size) in
 ArithmeticTreeCodes.encode(encode_term(full(ActiveLabels.subject m)))<bound /\
 ArithmeticTreeCodes.encode(encode_term(PassMachine.labels m))<bound /\
 inhabited(forall G b,derives G(Bank.models b)->widths G b(ArithmeticTreeCodes.numeral room)->
                      derives G(FixedDegreeQuote.packet j d b)).

Theorem compile t T c size (p:ty 0 ε t T) (static:GroundDegreeShape.stamp t<=c)
 (small:nodes t<=size):receipt t T (S(c+c)) size.
Proof.
 pose proof(@wf_empty nat RankSorts)as w.
 destruct(type_is_correct _ _ p w)as [g formed].
 destruct(choose _ _ _ _ p)as [s subject],(choose _ _ _ _ formed)as [v classifier].
 destruct(marked_row _ _ _ _ p ScopedEvaluation.empty w (fun i=>match i with end) s v g subject classifier formed)as [old [observed priced]].
 destruct(compact _ _ _ _ _ old)as [j [agree [grades count]]].
 pose proof observed as mark;rewrite <-agree in mark.
 set(d:=S(c+c)).
 pose proof(proj2(GroundDegreeShape.raw _ _ static p))as interior.
 assert(lit:maxRankLiteral t<=d)by(unfold d;pose proof(GroundDegreeShape.bounds t);lia).
 assert(level:levels j<=d)by(rewrite grades;exact(priced d interior lit)).
 rewrite (original _ _ _ _ subject) in count.
 assert(nkeys:instructions j<=2*size)by lia.
 pose proof(syntax_span _ _ _ _ mark d interior lit)as ss;rewrite selected_subject in ss.
 assert(code:ArithmeticTreeCodes.encode(Serialization.written j)<key_limit d size(hidden j)).
 { apply WrittenSize.key_size;eapply Nat.le_trans;[apply mass_bound|];apply Nat.mul_le_mono;[exact nkeys|].
   unfold field_limit;pose proof(Nat.mul_le_mono_l _ _ (32+2*d) small);lia. }
 assert(cap:FixedDegreeQuote.stamp j<=d).
 { unfold FixedDegreeQuote.stamp;rewrite same_degree;eapply label_bound;[exact mark|now apply inside_live]. }
 assert(wires:volume(ActiveLabels.select j)<=GroundDegreeWireSize.budget d size).
 { unfold GroundDegreeWireSize.budget;eapply Nat.le_trans;[apply(measured _ _ _ _ mark d size interior);[|exact small]|now apply Nat.mul_le_mono_l].
   unfold d;pose proof(GroundDegreeShape.bounds t);lia. }
 destruct(FixedDegreeQuote.at_degree j d cap)as [room write].
 exists(FixedDegreeQuote.Build_argument _ _ s v g (original _ _ _ _ subject)(original _ _ _ _ classifier)j),room.
 cbv beta iota zeta delta [FixedDegreeQuote.six].
 split;[exact mark|];split;[exact cap|];split;[exact level|];split;[exact nkeys|];split;[exact code|];split;[exact wires|].
 unfold volume in wires;split;[apply ReadbackTreeCodeEnvelope.tree_bound;exact(Nat.le_trans _ _ _ (Nat.le_add_r _ _) wires)|].
 split;[apply ReadbackTreeCodeEnvelope.tree_bound;exact(Nat.le_trans _ _ _ (Nat.le_add_l _ _) wires)|constructor;exact write].
Qed.

Theorem equality m n (different:m<>n):
 receipt(GroundDegreeCounter.r3 m n)(Codes.R3 m n)31(equality_budget m n).
Proof. apply(compile _ _ 15);[now apply equality_typed| |apply r3_nodes].
 pose proof(r3_stamp m n)as h;unfold GroundDegreeObservation.neq in h;now rewrite same in h.
Qed.
Theorem bounded n:receipt(bounded_term n)(Codes.R4 n)45(GroundDegreeBoundedSize.budget n).
Proof. apply(compile _ _ 22);[apply GroundDegreeBoundedResult.typed|apply r4_stamp|apply bounded_size]. Qed.
Print Assumptions equality.
Print Assumptions bounded.
