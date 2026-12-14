(** Read the comparison saved at an actual physical child. The sibling
    proof in this comparison keeps its own independent height budget. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ManuscriptHeightComparison Require DepthQuery History.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightSchedule Require ChildSlot.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticTreeCodes ArithmeticTermTowerBounds
 ArithmeticTypedSourceTreeViews ArithmeticTowerSyntax ArithmeticInductionSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term. Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Definition pick (left:bool) (x y:term):=if left then x else y.
Definition sum (left:bool) h other:=pick left(Add h other)(Add other h).
Lemma sum_ren left h other f:rn f(sum left h other)=sum left(rn f h)(rn f other).
Proof. destruct left;reflexivity. Qed.
Lemma bounds G left h other k (lt:derives G(Le(Succ k)h)):derives G(Le(Succ(sum left k other))(sum left h other)).
Proof. destruct left;[apply ComparisonQuery.peel_left|apply ComparisonQuery.peel_right];exact lt. Qed.
Local Ltac original m H result := pose proof(m _ H)as result;rewrite fact_rename in result;cbn[map]in result;rewrite ?ArithmeticTypedSourceTreeViews.tj_rename in result.
Local Ltac tag m H result := pose proof(m _ H)as result;unfold SubjectTags.row in result;rewrite fact_rename in result;cbn[map rn]in result;rewrite TagPackets.ceiling_ren in result.
Theorem physical G left e V H j key cs i h other height M end_digit fee p q d C s T U n x l y b Z
 (small:fee<=2^14)(member:nth_error cs i=Some(pick left p q))
 (md:derives G(Depth.model V H))(node:derives G(Depth.tree V H(pair_term j(pair_term key(codes cs)))h))
 (kept:derives G(Depth.tree V H(pick left q p)other))
 (sg:derives G(ArithmeticTowerSyntax.segment height M(e 6)(e 5)))
 (last:derives G(Le(ComparisonQuery.pos(e 4)(sum left h other))height))
 (parent:derives G(digit(e 5)(e 6)(ComparisonQuery.pos(e 4)(sum left h other))end_digit))
 (cap:derives G(Le end_digit(e 7)))(ih:derives G(History.prior e V H(sum left h other)))
 (lhs:derives G(fact(e 1)(Succ(e 0))Tree[p;tj d C s T]))(rhs:derives G(fact(e 1)(Succ(e 0))Tree[q;tj d C s U]))
 (depth:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (ltag:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)p x l))
 (rtag:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)q y b))
 (use:forall J f k z,mv G J f -> derives J(Le(Succ k)(rn f h)) ->
   derives J(digit(rn f(e 5))(rn f(e 6))(ComparisonQuery.pos(rn f(e 4))(sum left k(rn f other)))z) ->
   derives J(Le(it fee z)(rn f end_digit)) ->
   derives J(ComparisonQuery.output(ComparisonQuery.sites(act f e))z(rn f n)(rn f T)(rn f U)(rn f x)(rn f y)) ->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(forest:=DepthView.forest_of_node _ _ _ _ _ _ _ md node).
 pose(child:=DepthView.child _ _ _ _ _ _ _ member md forest).
 eapply (ChildSlot.funded G left V H _ h other height M (e 6)(e 5)(e 4)end_digit fee Z
  small child sg last parent);intros J f k z m lt credit selected paid.
 pose proof(m _ ih)as saved;rewrite History.prior_ren,sum_ren in saved.
 pose(level:=History.earlier _ _ _ _ _ _ saved(bounds _ left _ (rn f other) _ lt)).
 pose(room:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing fee J z)(transitive _ _ _ _ paid(m _ cap))).
 pose proof(m _ kept)as old;unfold Depth.tree in old;rewrite DepthView.row_ren in old.
 original m lhs L. original m rhs R. original m depth N. tag m ltag X. tag m rtag Y.
 apply(use J f k z m lt selected paid).
 destruct left;unfold sum,pick in *;cbn iota in *.
 all: eapply (DepthQuery.read J (act f e) (rn f V)(rn f H));[exact level|first[exact credit|exact old]|
 first[exact credit|exact old]|exact L|exact R|exact N|exact X|exact Y|exact room|exact selected].
Qed.
Print Assumptions physical.
