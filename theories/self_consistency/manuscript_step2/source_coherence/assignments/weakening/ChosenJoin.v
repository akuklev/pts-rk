(** Compare the chosen transformed original typing to the independent
    target at the shared physical subject. The tag operation can live in
    another raw checker. Both heights are read from the chosen graph. *)
From Stdlib Require Import List.
From ManuscriptHeightComparison Require DepthQuery.
From ManuscriptFormationHeight Require Depth.
From ManuscriptSourceStageTyping Require ComparisonQuery.
From ManuscriptArithmeticDecoration Require Storage SubjectTags.
From ManuscriptUntaggedEquality Require StagePacket.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallArguments ArithmeticBoundedDigits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Definition action (cut:bool) W R k u t v:=fact R(Succ W)(if cut then Substitute else Shift)
 ((if cut then [k;u;t] else [k;t])++[v]).
Theorem compare G e V H h j c q d C s A T n x l y b z cut W R k arg old_tag
 (both:derives G(DepthQuery.level e V H(Add h j)))
 (first:derives G(Depth.tree V H c h))(second:derives G(Depth.tree V H q j))
 (chosen:derives G(fact(e 1)(Succ(e 0))Tree[c;tj d C s A]))
 (other:derives G(fact(e 1)(Succ(e 0))Tree[q;tj d C s T]))
 (number:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (ch_tag:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)c x l))
 (target_tag:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)q y b))
 (fits:derives G(Le z(e 7)))
 (mark:derives G(ArithmeticBoundedDigits.digitF(e 5)(e 6)(ComparisonQuery.pos(e 4)(Add h j))z))
 (written:derives G(action cut W R k arg old_tag x)):
 derives G(And(action cut W R k arg old_tag y)(StagePacket.packet(ComparisonQuery.sites e)z n A T)).
Proof.
 pose(comp:=DepthQuery.read G e V H h j c q d C s A T n x l y b z both first second chosen other number ch_tag target_tag fits mark).
 apply and_intro;[|exact(and_right _ _ _ comp)].
 pose(same:=and_left _ _ _ comp);destruct cut.
 - exact(ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)same written).
 - exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)same written).
Qed.
Print Assumptions compare.
