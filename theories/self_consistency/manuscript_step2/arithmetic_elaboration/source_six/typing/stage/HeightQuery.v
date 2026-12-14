(** Use separate structural credits for two proof numbers. The actual rows
    pay for the input fields. Only the sum of the credits indexes the tape. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationBounds Require HeightCredit.
From ManuscriptSourceStageTyping Require Import ComparisonQuery ComparisonRows.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptUntaggedEquality Require StagePacket Occurrence.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticUniversalBlocks
 ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticCallSyntax ArithmeticTypedVariable ArithmeticAdditionOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation st:=subst_term.
Definition inputs (e a:nat->term) h k:=
 And(HeightCredit.fits h(a 0))(And(HeightCredit.fits k(a 1))
 (And(fact(e 1)(Succ(e 0))Tree[a 0;tj(a 2)(a 3)(a 4)(a 5)])
 (And(fact(e 1)(Succ(e 0))Tree[a 1;tj(a 2)(a 3)(a 4)(a 6)])
 (And(fact(e 1)(Succ(e 0))Natural[a 2;a 7])
 (And(SubjectTags.row(Storage.ceiling(e 0))(e 2)(a 0)(a 8)(a 9))
 (And(SubjectTags.row(Storage.ceiling(e 0))(e 2)(a 1)(a 10)(a 11))
 (ArithmeticBoundedDigits.digitF(e 5)(e 6)(pos(e 4)(Add h k))(a 12)))))))).
Definition branch e a h k:=Imp(inputs e a h k)(output(sites e)(a 12)(a 7)(a 5)(a 6)(a 8)(a 10)).
Definition level e h k:=alls 13(limit e)(branch(RoundLogic.mapped(up 13)e)Var(up 13 h)(up 13 k)).
Lemma small e h k:bounded(level e h k).
Proof. apply alls_bounded,bounded_imp;[unfold inputs|unfold output];
 repeat first[apply bounded_and|apply fact_bounded|apply ArithmeticBoundedDigits.digit_bounded|apply StagePacket.small|constructor]. Qed.
Lemma branch_sub e a h k f:subst_formula f(branch e a h k)=
 branch(RoundLogic.mapped(st f)e)(RoundLogic.mapped(st f)a)(st f h)(st f k).
Proof. unfold branch,inputs,output,SubjectTags.row,HeightCredit.fits;cbn[subst_formula];
 rewrite !fact_subst,StagePacket.packet_sub,ArithmeticBoundedDigitSubstitution.bounded_digit_subst.
 unfold pos,tj;cbn[map st];rewrite !TagPackets.ceiling_sub,!ArithmeticCallSyntax.numeral_subst,
 !ArithmeticTypedVariable.unary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Theorem read G e h k p q d C s T U n x l y j z (all:derives G(level e h k))
 (hp:derives G(HeightCredit.fits h p))(hq:derives G(HeightCredit.fits k q))
 (left:derives G(fact(e 1)(Succ(e 0))Tree[p;tj d C s T]))(right:derives G(fact(e 1)(Succ(e 0))Tree[q;tj d C s U]))
 (depth:derives G(fact(e 1)(Succ(e 0))Natural[d;n]))
 (lhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)p x l))(rhs:derives G(SubjectTags.row(Storage.ceiling(e 0))(e 2)q y j))
 (bound:derives G(Le z(e 7)))(digit:derives G(ArithmeticBoundedDigits.digitF(e 5)(e 6)(pos(e 4)(Add h k))z)):
 derives G(output(sites e)z n T U x y).
Proof.
 pose(a:=registers p q d C s T U n x l y j z).
 pose(fit:=ComparisonRows.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left right depth lhs rhs bound).
 pose proof(ArithmeticUniversalBlocks.assigned 13 G(limit e)_ a fit all)as block.
 rewrite branch_sub,!ArithmeticLocalAssignments.assign_up in block.
 unfold branch,inputs,output,sites,RoundLogic.mapped in block;cbn beta in block;
 rewrite !ArithmeticLocalAssignments.assign_up in block.
 erewrite (Occurrence.packet_ext _ (sites e)) in block by (intro i;apply ArithmeticLocalAssignments.assign_up).
 change(derives G(Imp(inputs e a h k)(output(sites e)z n T U x y)))in block.
 apply(imp_elim _ _ _ block);repeat first[exact hp|exact hq|exact left|exact right|exact depth|exact lhs|exact rhs|exact digit|apply and_intro].
Qed.
Print Assumptions small.
Print Assumptions read.
