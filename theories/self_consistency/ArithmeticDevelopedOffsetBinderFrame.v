(** Both subterms of an offset lambda have an actual registered offset
    edge. The child rank observation pays the successor depth and cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedCompactRows
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedObservedNode
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedOffsetFrame ArithmeticDevelopedOffsetBinder ArithmeticDevelopedQueryPath ArithmeticDevelopedOffsetPrefix.
Module ArithmeticDevelopedOffsetBinderFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation lam:=(binary TLam). Local Abbreviation tag:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation now:=ArithmeticDevelopedObservedNode.now.
Lemma depth_bound G p n t l (hit:derives G(now p n t l)):derives G(Le n(rank p)).
Proof. eapply(ArithmeticDevelopedObservedNode.open_node G p n t l _ hit);intros J z d g h ext row;cbn[rename_formula];rewrite ArithmeticUniformStampObservers.rank_ren;exact(ArithmeticRankedCompactRows.field J(ArithmeticUniformRankedNodes.pars(ArithmeticSuperdevelopmentSubstitutionInduction.ren z p))d(rename_term z n)(rename_term z t)(rename_term z l)g h 1 row). Qed.
Theorem children G p s f x g i a b F X (models:derives G(ArithmeticUniformStampObservers.models p))
 (ranges:ArithmeticDevelopedQueryPath.room G p s)(op:derives G(ArithmeticDevelopedQueryPath.shift p s))
 (start:derives G(Eq(s 1)(lam f x)))(label:derives G(Eq(s 2)(tag g i a b)))(stop:derives G(Eq(s 4)(lam F X))):
 derives G(And(prefix p(key(s 0)f a)(key(s 3)F a))(prefix p(key(Succ(s 0))x b)(key(Succ(s 3))X b))).
Proof.
 pose(depth:=and_left _ _ _ op). pose(tail:=and_right _ _ _ op). pose(cut:=and_left _ _ _ tail).
 pose(offset:=ArithmeticDevelopedOffsetFrame.rename_edge G p(s 5)(s 6)_ _ _ _ start stop(and_left _ _ _ (and_right _ _ _ tail))).
 pose(ends:=ArithmeticDevelopedOffsetFrame.named G p(s 3)_ _ _ _ stop label(and_right _ _ _ (and_right _ _ _ tail))).
 pose(both:=ArithmeticDevelopedOffsetBinder.observed G p(s 3)F X g i a b models ends).
 pose(P:=ArithmeticBinaryConstructors.LamNode).
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P f x(rank p)(left_equality _ _ _ _ start(ranges 1 ltac:(lia))))as [lf lx].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P F X(rank p)(left_equality _ _ _ _ stop(ranges 4 ltac:(lia))))as [lF lX].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G P g i a b(rank p)(left_equality _ _ _ _ label(ranges 2 ltac:(lia))))as [[[_ _]la]lb].
 pose(db:=depth_bound G p(Succ(s 3))X b(and_right _ _ _ both)).
 assert(start_bound:derives G(Le(Succ(s 0))(rank p))).
 { eapply transitive;[|exact db];eapply ArithmeticSuccessorDeductions.successor_monotone.
   eapply right_equality;[apply symmetry;exact depth|apply ArithmeticAdditionCancellation.extend_right]. }
 pose(kfit:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ cut)start_bound).
 assert(up:derives G(Eq(Succ(s 3))(Add(Succ(s 0))(s 6))))by(eapply transitivity;[exact(successor _ _ _ depth)|apply symmetry,ArithmeticSuccessorDeductions.left_successor]).
 apply and_intro.
 - eapply(ArithmeticDevelopedOffsetFrame.one G p(s 0)(s 3)(s 5)(s 6)f a F);[|exact depth|exact cut|exact(ArithmeticDevelopedOffsetBinder.child G true p _ _ _ _ _ _ offset)|exact(and_left _ _ _ both)].
   intros [|[|[|[|[|[|[|j]]]]]]] h;first[exact lf|exact la|exact lF|apply ranges;lia|lia].
 - eapply(ArithmeticDevelopedOffsetFrame.one G p(Succ(s 0))(Succ(s 3))(Succ(s 5))(s 6)x b X);[|exact up|exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ cut)|exact(ArithmeticDevelopedOffsetBinder.child G false p _ _ _ _ _ _ offset)|exact(and_right _ _ _ both)].
   intros [|[|[|[|[|[|[|j]]]]]]] h;first[exact start_bound|exact db|exact kfit|exact lx|exact lb|exact lX|apply ranges;lia|lia].
Qed.
End ArithmeticDevelopedOffsetBinderFrame.
Print Assumptions ArithmeticDevelopedOffsetBinderFrame.children.
