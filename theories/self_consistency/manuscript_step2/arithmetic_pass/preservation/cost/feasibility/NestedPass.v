(** Object-EA price of an old pass node with independently smaller children.
    The two extra places in the inner exponent pay two doublings of that
    exponent. No receiver or pass predicate occurs in this arithmetic lemma. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticOrderDeductions ArithmeticEquality ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticProductComparison ArithmeticExponentLaws ArithmeticNumeralExponent ArithmeticNumeralDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition height n:=Add(numeral 8)(Add n n).
Definition ceiling n:=Exp(Exp(height n)).
Definition size m l r:=Add(Add(Add(numeral 1)m)l)r.
Definition charge m l r:=Mul(Mul(numeral 8192)(size m l r))(size m l r).
Local Abbreviation le G x y:=(derives G(Le x y)).
Local Abbreviation eqn G x y:=(derives G(Eq x y)).
Local Abbreviation sub:=ArithmeticAdditionOrder.monotone.
Local Abbreviation more:=ArithmeticSuccessorDeductions.successor_monotone.

Lemma mono G i n (b:le G i n):le G(ceiling i)(ceiling n).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticExponentLaws.monotone,
 ArithmeticAdditionOrder.right_monotone,sub;exact b. Qed.
Lemma height_next G n:eqn G(height(Succ n))(Succ(Succ(height n))).
Proof. unfold height;eapply transitivity;[apply addition_right,ArithmeticSuccessorDeductions.double_successor|].
 eapply transitivity;[apply arithmetic,addition_successor|apply successor,arithmetic,addition_successor]. Qed.
Lemma covers G n:le G(Succ n)(ceiling n).
Proof. eapply transitive with(t:=Succ(height n)).
 - apply more;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[apply ArithmeticExponentLaws.lower|].
   eapply transitive;[apply successor_right,reflexive|apply ArithmeticExponentLaws.lower].
Qed.
Lemma add_below G a b h (x:le G a(Exp h))(y:le G b(Exp h)):le G(Add a b)(Exp(Succ h)).
Proof. eapply right_equality;[apply symmetry,arithmetic,exponent_successor|exact(sub _ _ _ _ _ x y)]. Qed.
Lemma mul_below G a b h j (x:le G a(Exp h))(y:le G b(Exp j)):le G(Mul a b)(Exp(Add h j)).
Proof. eapply right_equality;[apply symmetry,ArithmeticExponentLaws.sum|exact(ArithmeticProductComparison.monotone _ _ _ _ _ x y)]. Qed.
Lemma sum_bound G n l r (left:le G l(ceiling n))(right:le G r(ceiling n)):
 le G(size(Succ n)l r)(Exp(Succ(Succ(Exp(height n))))).
Proof. pose(m:=covers G n).
 assert(one:le G(numeral 1)(ceiling n))by(eapply transitive;[apply more,zero|exact m]).
 unfold size;eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 apply add_below;apply add_below;assumption.
Qed.
Lemma transfer G i x:eqn G(Add(Succ i)x)(Add i(Succ x)).
Proof. eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply symmetry,arithmetic,addition_successor]. Qed.
Lemma exponent_room G n:le G(numeral 15)(Exp(height n)).
Proof.
 eapply transitive with(t:=numeral 16);[apply ArithmeticNumeralDeductions.order;lia|].
 eapply left_equality;[exact(ArithmeticNumeralExponent.power 4 G)|apply ArithmeticExponentLaws.monotone].
 eapply transitive with(t:=numeral 8);[apply ArithmeticNumeralDeductions.order;lia|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Lemma constant_room G x (room:le G(numeral 15)x):le G(Add(numeral 13)(Succ(Succ x)))(Add x x).
Proof.
 eapply left_equality with(s:=Add(numeral 15)x);[|apply ArithmeticAdditionOrder.left_monotone,room].
 eapply transitivity;[exact(transfer G(numeral 14)x)|exact(transfer G(numeral 13)(Succ x))].
Qed.
Lemma four_parts G n:eqn G(Exp(height(Succ n)))
 (Add(Add(Exp(height n))(Exp(height n)))(Add(Exp(height n))(Exp(height n)))).
Proof.
 eapply transitivity;[apply exponential,height_next|].
 eapply transitivity;[apply arithmetic,exponent_successor|].
 eapply transitivity;[apply addition_left,arithmetic,exponent_successor|apply addition_right,arithmetic,exponent_successor].
Qed.
Theorem quadratic G n l r(left:le G l(ceiling n))(right:le G r(ceiling n)):
 le G(charge(Succ n)l r)(ceiling(Succ n)).
Proof.
 pose(x:=Exp(height n));pose(b:=sum_bound _ _ _ _ left right).
 pose(slack:=constant_room G x(exponent_room G n)).
 assert(rate:le G(numeral 8192)(Exp(numeral 13))).
 { eapply left_equality;[exact(ArithmeticNumeralExponent.power 13 G)|apply reflexive]. }
 eapply transitive;[exact(mul_below _ _ _ _ _ (mul_below _ _ _ _ _ rate b)b)|].
 apply ArithmeticExponentLaws.monotone.
 eapply right_equality;[apply symmetry,four_parts|].
 apply sub;[exact slack|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact slack]].
Qed.
Theorem children G n i j l r (il:le G i n)(jr:le G j n)(left:le G l(ceiling i))(right:le G r(ceiling j)):
 le G(charge(Succ n)l r)(ceiling(Succ n)).
Proof. apply quadratic;[exact(transitive _ _ _ _ left(mono _ _ _ il))|exact(transitive _ _ _ _ right(mono _ _ _ jr))]. Qed.
Definition sentence:=let n:=Var 4 in let i:=Var 3 in let j:=Var 2 in let l:=Var 1 in let r:=Var 0 in
 All(All(All(All(All(Imp(Le i n)(Imp(Le j n)(Imp(Le l(ceiling i))(Imp(Le r(ceiling j))
 (Le(charge(Succ n)l r)(ceiling(Succ n))))))))))).
Theorem universal:derives [] sentence.
Proof. do 5 apply all_intro;do 4 apply imp_intro;eapply children;
 [do 3 apply under|do 2 apply under|apply under|];apply here. Qed.
Print Assumptions universal.
