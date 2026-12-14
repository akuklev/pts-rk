(** An offset between two registered applications induces one registered
    prefix edge on each child, with the same cutoff and amount. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepInduction
 ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedOffsetApplication ArithmeticDevelopedQueryPath ArithmeticDevelopedObservedNode ArithmeticUniformStampObservers.
Module ArithmeticDevelopedOffsetFrame.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation edge:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge. Local Abbreviation now:=ArithmeticDevelopedObservedNode.now.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Definition offset_motive:=ArithmeticRankedOccurrenceInduction.Motive(fun p k a t u _ _=>edge p k a t u)
 (fun p k a t u _ _=>ArithmeticFusedOccurrenceCopyOffsetEdge.bounded_edge p k a t u)
 (fun p q k a t u _ _ same=>ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ext p q k a t u same)
 (fun p k a t u _ _ f=>ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren p k a t u f)
 (fun p k a t u _ _ f=>ArithmeticFusedOccurrenceCopyOffsetEdge.edge_sub p k a t u f).
Definition observed_motive:=ArithmeticRankedOccurrenceInduction.Motive(fun p n t l _ _ _=>now p n t l)
 (fun p n t l _ _ _=>ArithmeticDevelopedObservedNode.now_bounded p n t l)
 (fun p q n t l _ _ _ same=>ArithmeticDevelopedObservedNode.now_ext p q n t l same)
 (fun p n t l _ _ _ f=>ArithmeticDevelopedObservedNode.now_ren p n t l f)
 (fun p n t l _ _ _ f=>ArithmeticDevelopedObservedNode.now_sub p n t l f).
Lemma rename_edge G p k d t u T U(et:derives G(Eq t T))(eu:derives G(Eq u U))(op:derives G(edge p k d t u)):derives G(edge p k d T U).
Proof. exact(ArithmeticUniformSweepInduction.move G offset_motive p k d t u Zero Zero k d T U Zero Zero
 (eq_reflexivity _ _)(eq_reflexivity _ _)et eu(eq_reflexivity _ _)(eq_reflexivity _ _)op). Qed.
Lemma named G p n t l T L(et:derives G(Eq t T))(el:derives G(Eq l L))(at0:derives G(now p n t l)):derives G(now p n T L).
Proof. exact(ArithmeticUniformSweepInduction.move G observed_motive p n t l Zero Zero Zero n T L Zero Zero Zero (eq_reflexivity _ _)et el(eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)at0). Qed.
Lemma one G p n m k d f l F (bounds:forall i,i<7->derives G(Le(nth i[n;f;l;m;F;k;d]Zero)(rank p)))
 (depth:derives G(Eq m(Add n d)))(cut:derives G(Le k n))(off:derives G(edge p k d f F))(at0:derives G(now p m F l)):
 derives G(prefix p(key n f l)(key m F l)).
Proof. eapply(ArithmeticDevelopedOffsetPrefix.one G p(fun i=>nth i[n;f;l;m;F;k;d]Zero)bounds);repeat first[exact depth|exact cut|exact off|exact at0|apply and_intro]. Qed.
Theorem children G p s f x g a b F X (models:derives G(ArithmeticUniformStampObservers.models p))
 (ranges:ArithmeticDevelopedQueryPath.room G p s)(op:derives G(ArithmeticDevelopedQueryPath.shift p s))
 (start:derives G(Eq(s 1)(app f x)))(label:derives G(Eq(s 2)(tag g a b)))(stop:derives G(Eq(s 4)(app F X))):
 derives G(And(prefix p(key(s 0)f a)(key(s 3)F a))(prefix p(key(s 0)x b)(key(s 3)X b))).
Proof.
 pose(depth:=and_left _ _ _ op). pose(tail:=and_right _ _ _ op). pose(cut:=and_left _ _ _ tail).
 pose(offset:=rename_edge G p(s 5)(s 6)_ _ _ _ start stop(and_left _ _ _ (and_right _ _ _ tail))).
 pose(ends:=named G p(s 3)_ _ _ _ stop label(and_right _ _ _ (and_right _ _ _ tail))).
 pose(both:=ArithmeticDevelopedOffsetApplication.observed G p(s 3)F X g a b models ends).
 pose(P:=ArithmeticBinaryConstructors.AppNode).
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P f x(rank p)(left_equality _ _ _ _ start(ranges 1 ltac:(lia))))as [lf lx].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G P F X(rank p)(left_equality _ _ _ _ stop(ranges 4 ltac:(lia))))as [lF lX].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G P g Zero a b(rank p)(left_equality _ _ _ _ label(ranges 2 ltac:(lia))))as [[[_ _]la]lb].
 apply and_intro.
 - eapply(one G p(s 0)(s 3)(s 5)(s 6)f a F);[|exact depth|exact cut|exact(ArithmeticDevelopedOffsetApplication.child G true p _ _ _ _ _ _ offset)|exact(and_left _ _ _ both)].
   intros [|[|[|[|[|[|[|i]]]]]]] h;first[exact lf|exact la|exact lF|apply ranges;lia|lia].
 - eapply(one G p(s 0)(s 3)(s 5)(s 6)x b X);[|exact depth|exact cut|exact(ArithmeticDevelopedOffsetApplication.child G false p _ _ _ _ _ _ offset)|exact(and_right _ _ _ both)].
   intros [|[|[|[|[|[|[|i]]]]]]] h;first[exact lx|exact lb|exact lX|apply ranges;lia|lia].
Qed.
End ArithmeticDevelopedOffsetFrame.
Print Assumptions ArithmeticDevelopedOffsetFrame.children.
