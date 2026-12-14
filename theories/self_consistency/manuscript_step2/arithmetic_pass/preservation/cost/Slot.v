(** The physical 2048-position slot pays the compact certificate, both
    exact row writes, and the numeric capacities of the two receivers. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticCheckerFacts.
From ManuscriptArithmeticEquations Require EquationRows.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptRoundPropagation Require Room.
From ManuscriptPassRounds Require RoundSlot.
From ManuscriptPassCertificateCost Require Import Rewrite Pricing Hit Composition.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma six G v:derives G(Le(it 256(Room.raw v))(Room.six v)).
Proof. change(derives G(Le(Workspace.price(Room.raw v))(Room.six v)));rewrite Room.raw_to_six;apply reflexive. Qed.
Lemma labels G v:derives G(Le(it 256(Room.raw v))(Room.marks v)).
Proof. eapply transitive;[apply six|apply ArithmeticTermTowerBounds.height_monotone;lia]. Qed.
Lemma witness G v B old w (b:derives G(Le B(Room.raw v)))(o:derives G(Le old(Room.raw v)))(t:derives G(ticket B old w)):
 derives G(Le w(it 1312 v)).
Proof. change(derives G(Le w(it 32(Room.raw v))));exact(transitive _ _ _ _ t(Composition.width _ _ _ _ b o)). Qed.
Theorem fired G v R TH LH X K k a h l B p q proc_op arg body i j A T f u
 (M:derives G(Rewrite.table X K))(operator:derives G(ticket B p proc_op))(operand:derives G(ticket B q arg))
 (inside:derives G(Le body proc_op))(trace:derives G(Rewrite.row X K B arg body(written k a)))
 (b:derives G(Le B(Room.raw v)))(old:derives G(Le(Hit.whole i j A T f u p q)v))
 (typing:derives G(TypingProgram.model(Room.six v)R(Succ(Room.raw v))TH))(mark:derives G(CertificateLabels.model(Room.marks v)LH))
 (payloads:raw_room G(Room.raw v)k a)(h0:derives G(Le h(Room.raw v)))(l0:derives G(Le l(Room.raw v)))
 (children:derives G(EquationRows.rows TH(Succ(Room.six v))(TypingProgram.recursive_rows(Pricing.rule k)a)))
 (original:derives G(EquationRows.rows R(Succ(Room.raw v))(TypingProgram.original(Pricing.rule k)a)))
 (marked:derives G(CertificateLabels.premises(Room.marks v)LH k(label_regs k a h l))):
 derives G(And(Le(written k a)(it 1312 v))(And(ticket B(Hit.whole i j A T f u p q)(written k a))
  (Hit.paired (Room.six v) TH(Room.marks v)LH k a h l))).
Proof.
 pose(old':=transitive _ _ _ _ old(ArithmeticTermTowerBounds.increasing 1280 G v)).
 pose(out:=Composition.at_receivers G(Room.raw v)R(Room.six v)TH(Room.marks v)LH X K k a h l B p q proc_op arg body i j A T f u
   M operator operand inside trace b old' typing mark(six G v)(labels G v)payloads h0 l0 children original marked).
 exact(and_intro _ _ _ (witness _ _ _ _ _ b old'(and_left _ _ _ out))out).
Qed.
Theorem next_digit G e i v z w (tower:derives G(RoundSlot.valid e))
 (last:derives G(Le(RoundSlot.index e(e 0))(e 9)))(more:derives G(Le(Succ i)(e 0)))
 (here:derives G(RoundSlot.selected e i v))(there:derives G(RoundSlot.selected e(Succ i)z))
 (proof:derives G(Le w(it 1312 v))):derives G(And(Le w z)(And(Le(Room.table_bill(Room.six v))z)(Le(Room.table_bill(Room.marks v))z))).
Proof.
 pose(segment:=Room.complete G e i v z tower last more here there).
 repeat apply and_intro;eapply transitive;[|exact segment| |exact segment| |exact segment].
 - eapply transitive;[exact proof|apply ArithmeticTermTowerBounds.height_monotone;lia].
 - apply Room.size,ArithmeticTermTowerBounds.height_monotone;lia.
 - apply Room.size,reflexive.
Qed.
Print Assumptions fired.
Print Assumptions next_digit.
