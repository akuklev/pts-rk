(** Per-occurrence height payment. The equality proof is the first physical
    child, and the old body is any member of the remaining children. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredRebase Require Endpoint Insertion Converted.
From ManuscriptFormationDepth Require Margin Recurrence.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticPairDeductions ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticAdditionAssociativity ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticProductComparison ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation eqn G n m:=(derives G(Eq n m)).
Fixpoint bump (n:nat)t:=match n with O=>t|S i=>Succ(bump i t)end.
Lemma push n G x y:eqn G(Add(bump n x)y)(bump n(Add x y)).
Proof. induction n;[apply eq_reflexivity|eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticEquality.successor,IHn]]. Qed.
Lemma plus n G x:eqn G(Add(numeral n)x)(bump n x).
Proof. induction n;[apply ArithmeticAdditionOrder.left_zero|eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticEquality.successor,IHn]]. Qed.
Lemma bump_mono n G x y(h:le G x y):le G(bump n x)(bump n y).
Proof. induction n;[exact h|apply ArithmeticSuccessorDeductions.successor_monotone,IHn]. Qed.
Lemma pad n m G x y (size:n<=m)(h:le G x y):le G(bump n x)(Add(numeral m)y).
Proof. eapply left_equality;[exact(plus n G x)|apply ArithmeticAdditionOrder.monotone;[apply ArithmeticTreeDeductions.numeral_order;lia|exact h]]. Qed.
Theorem occurrence G j r (a:env) d rest i h
 (decl:le G(a 8)d)(body:le G h(nth i rest Zero)):
 let l:=codes(d::rest) in let top:=pair_term j(pair_term r l) in
 (le G(Insertion.ceiling a h)l * le G(Converted.height a d)l *
 le G(bump 4(Endpoint.fee a d h))top)%type.
Proof.
 pose(t:=codes rest);pose(sum:=Add d t);pose(sq:=Margin.square sum).
 pose(l:=codes(d::rest));pose(mid:=pair_term r l).
 pose(large:=ArithmeticPairDeductions.square_lower G sum).
 pose(dsum:=ArithmeticAdditionCancellation.extend_right G d t).
 pose(ds:=transitive _ _ _ _ decl(transitive _ _ _ _ dsum large)).
 pose(hs:=transitive _ _ _ _ body(RuleStorage.component rest i G)).
 assert(bd:le G(Insertion.ceiling a h)l).
 { eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor|].
   eapply(pad 1 32);[lia|]. exact(transitive _ _ _ _(ArithmeticAdditionOrder.monotone _ _ _ _ _ decl hs)large). }
 assert(rate:le G(Add(numeral 2)(Converted.height a d))l).
 { eapply left_equality;[apply ArithmeticEquality.symmetry;exact(plus 2 _ _)|].
   change(le G(bump 4(Add(Succ(a 8))d))l).
   eapply left_equality;[exact(push 4 _ _ _)|]. apply ArithmeticAdditionOrder.left_monotone.
   exact(pad 5 32 _ _ _ ltac:(lia) ds). }
 pose(uh:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(numeral 2)(Converted.height a d))rate).
 pose(lm:=ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G r l)).
 assert(stored:le G(Succ(a 8))mid).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(transitive _ _ _ _ bd lm)]. }
 pose(pay:=transitive _ _ _ _ (ArithmeticProductComparison.monotone _ _ _ _ _ rate bd)(Margin.square_right G l r l(reflexive _ _))).
 pose(four:=transitive _ _ _ _ (ArithmeticTreeDeductions.numeral_order 4 32 ltac:(lia) G)(ArithmeticPairDeductions.tag_bound G r l)).
 repeat split;try assumption.
 eapply transitive;[exact(pad 4 4 _ _ _ ltac:(lia)(reflexive _ _))|].
 eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact four|apply ArithmeticAdditionOrder.monotone;[exact stored|exact pay]]|].
 eapply transitive;[eapply left_equality;[apply ArithmeticAdditionAssociativity.associative|apply reflexive]|].
 eapply transitive;[apply Recurrence.triple;eapply transitive;[exact(ArithmeticTreeDeductions.numeral_order 3 4 ltac:(lia) G)|exact four]|].
 apply Margin.square_right,reflexive.
Qed.
Print Assumptions occurrence.
