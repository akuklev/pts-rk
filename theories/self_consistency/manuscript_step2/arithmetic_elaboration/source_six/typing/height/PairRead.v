(** Descend simultaneously to the domain/body or operator/operand pair.
    The intermediate digit only selects the second budget. No comparison
    of a child subject with the other parent subject is required. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From ManuscriptHeightComparison Require ChildRead History.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightSchedule Require ChildSlot.
From ManuscriptUntaggedEquality Require Occurrence.
From ManuscriptPassSize Require PhaseDigit.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules ArithmeticBoundedDigits ArithmeticTermTowerBounds ArithmeticTowerSyntax
 ArithmeticTowerRowSyntax ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticDomainSyntax ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac original m H result:=pose proof(m _ H)as result;rewrite fact_rename in result;cbn[map]in result;rewrite ?ArithmeticTypedSourceTreeViews.tj_rename in result.
Local Ltac tag m H result:=pose proof(m _ H)as result;unfold SubjectTags.row in result;rewrite fact_rename in result;cbn[map rn]in result;rewrite TagPackets.ceiling_ren in result.
Theorem physical G e V H j1 key1 cs1 i j2 key2 cs2 j h k height M parent fee p q d C s T U n x l y b Z
 (small:fee<=2^14)(left_slot:nth_error cs1 i=Some p)(right_slot:nth_error cs2 j=Some q)
 (model:derives G(Depth.model V H))
 (left_node:derives G(Depth.tree V H(pair_term j1(pair_term key1(codes cs1)))h))
 (right_node:derives G(Depth.tree V H(pair_term j2(pair_term key2(codes cs2)))k))
 (segment:derives G(ArithmeticTowerSyntax.segment height M(e 6)(e 5)))
 (last:derives G(Le(ComparisonQuery.pos(e 4)(Add h k))height))
 (pd:derives G(digit(e 5)(e 6)(ComparisonQuery.pos(e 4)(Add h k))parent))
 (cap:derives G(Le parent(e 7)))(ih:derives G(History.prior e V H(Add h k)))
 (lhs:derives G(fact(e 1)(Succ(e 0))Tree[p;tj d C s T]))(rhs:derives G(fact(e 1)(Succ(e 0))Tree[q;tj d C s U]))
 (depth:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (ltag:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)p x l))
 (rtag:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)q y b))
 (use:forall J f z,mv G J f -> derives J(Le(it fee z)(rn f parent)) ->
   derives J(ComparisonQuery.output(ComparisonQuery.sites(act f e))z(rn f n)(rn f T)(rn f U)(rn f x)(rn f y)) ->
   derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(smaller:=DepthView.child _ _ _ _ _ _ _ right_slot model(DepthView.forest_of_node _ _ _ _ _ _ _ model right_node)).
 eapply(ChildSlot.funded G false V H q k h height M(e 6)(e 5)(e 4)parent 0 Z ltac:(lia) smaller segment last pd).
 intros I f v mid mv0 lt row selected midpaid.
 pose(le:=ComparisonQuery.peel_right I (rn f h)(rn f k)v lt).
 pose(order:=ArithmeticCallBounds.forget_successor _ _ _ le).
 pose proof(mv0 _ ih)as prior;rewrite History.prior_ren in prior.
 pose(restricted:=ArithmeticPrefixRules.restrict _ _ _ _ prior order).
 pose proof(mv0 _ segment)as sg;rewrite ArithmeticTowerRowSyntax.segment_rename in sg.
 pose proof(mv0 _ last)as endbound;cbn[rename_formula]in endbound;unfold ComparisonQuery.pos in endbound;cbn[rn]in endbound;rewrite ArithmeticCallSyntax.numeral_rename in endbound.
 pose proof(mv0 _ left_node)as tree;unfold Depth.tree in tree;rewrite DepthView.row_ren,!ArithmeticCallSyntax.pair_rename,ArithmeticTypedSourceApplicationRules.codes_rename in tree.
 pose(wide:=transitive _ _ _ _ (PhaseDigit.ordered I(rn f(e 4)) _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ order))endbound).
 pose proof(mv0 _ model)as md;rewrite Depth.model_ren in md.
 original mv0 lhs L. original mv0 rhs R. original mv0 depth N. tag mv0 ltag X. tag mv0 rtag Y.
 assert(member:nth_error(map(rn f)cs1)i=Some(rn f p))by(rewrite nth_error_map,left_slot;reflexivity).
 eapply(ChildRead.physical I true(act f e)(rn f V)(rn f H)(rn f j1)(rn f key1)(map(rn f)cs1)i(rn f h)v
 (rn f height)(rn f M)mid fee (rn f p)(rn f q)(rn f d)(rn f C)(rn f s)(rn f T)(rn f U)(rn f n)(rn f x)(rn f l)(rn f y)(rn f b)
 _ small member md tree row sg wide selected (transitive _ _ _ _ midpaid(mv0 _ cap))restricted L R N X Y).
 intros J g u z mv1 _ _ pay D. rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use J (fun a=>g(f a)) z).
 - intros F P;pose proof(mv1 _ (mv0 _ P))as E;rewrite ArithmeticDomainSyntax.rename_formula_comp in E;exact E.
 - pose proof(mv1 _ midpaid)as bound;cbn[rename_formula]in bound;rewrite ArithmeticEquality.rename_term_comp in bound.
   exact(transitive _ _ _ _ pay bound).
 - unfold ComparisonQuery.output in D|-*;rewrite !ArithmeticEquality.rename_term_comp in D.
   pose(E:=and_left _ _ _ D). apply and_intro;[exact E|].
   pose proof(and_right _ _ _ D)as family.
   erewrite (Occurrence.packet_ext (ComparisonQuery.sites(act g(act f e))) (ComparisonQuery.sites(act (fun a=>g(f a))e))) in family
    by (intro a;apply ArithmeticEquality.rename_term_comp). exact family.
Qed.
Print Assumptions physical.
