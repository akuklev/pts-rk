(** Substitute an earlier signed proof after selecting its true receiver
    erasures, using the original operand Code to reconstruct its scope. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptPassSignedWalk Require RoundFunds Allocation Converted.
From ManuscriptPassSignedCut Require PaidStep.
From ManuscriptPaidConversion Require Import Seed.
From ManuscriptPaidConversion Require OperandScope.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Local Abbreviation env:=RoundLogic.env. Local Abbreviation act f e:=(RoundLogic.mapped (rn f) e).
Definition ticket(e:env)x y:=PaidStep.ticket Tree(it 1536(e 0))(e 6)(RoundFunds.base(e 0))(e 23)(e 11)x y.
Lemma ticket_ren e x y f:rename_formula f(ticket e x y)=ticket(act f e)(rn f x)(rn f y).
Proof. unfold ticket,RoundFunds.base;rewrite PaidStep.ticket_ren,!ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Abbreviation selected e t y:=(erases(it 1536(e 0))(e 6)(e 11)t y).
Lemma at_basis G e B x y (h:inputs G e) (space:derives G(Le(OperandScope.price(Add(e 11)(e 14)))(RoundFunds.basis(e 0))))
 (m:derives G(model(RoundFunds.basis(e 0))B(Succ(RoundFunds.basis(e 0)))))
 (lc:derives G(selected e(e 17)x))(rc:derives G(selected e(e 18)y)):derives G(ticket e x y).
Proof.
 pose(z:=RoundFunds.regs(e 0)(e 1)(e 2)(e 3)(e 4)B(e 5)(e 6)(e 11)(e 14)).
 pose(fees:=RoundFunds.fund G(e 0)(e 1)(e 2)(e 3)(e 4)B(e 5)(e 6)(e 11)(e 14)
  (Seed.original _ _ h)(Seed.syntax _ _ h)m(Seed.destination _ _ h)(Seed.joint _ _ h)(Seed.old_raw _ _ h)(Seed.old_six _ _ h)).
 pose(scope:=OperandScope.recover G(e 7)(e 8)(e 9)(e 10)(e 11)(e 13)(e 14)_ B
   (Seed.donor_raw _ _ h)(Seed.donor_six _ _ h)(Seed.operand _ _ h)m space).
 eapply(Allocation.open_tables G z(e 12)_ fees(Seed.at_cut _ _ h)scope).
 intros J f R T U Q D mv machine fixed state;rewrite ticket_ren.
 pose(e':=act f e). pose(v:=Seed.move G J f e mv h).
 pose proof(mv _ lc)as left;pose proof(mv _ rc)as right;rewrite erases_ren in left,right.
 unfold ticket,RoundFunds.base,RoundLogic.mapped;rewrite <-(ArithmeticTermTowerBounds.iterate_rename 1536(e 0)f),
   <-(ArithmeticTermTowerBounds.iterate_rename 768(e 0)f).
 exact(Converted.equation J machine(e' 7)(e' 8)(e' 9)(e' 10)(e' 11)(e' 12)Zero(e' 14)
  (e' 13)(e' 15)(e' 16)(e' 17)(e' 18)(e' 19)(e' 20)(rn f x)(rn f y)(e' 23) fixed state
  (Seed.given _ _ v)(Seed.donor_raw _ _ v)(Seed.donor_six _ _ v)(Seed.operand _ _ v)(Seed.left_source _ _ v)(Seed.right_source _ _ v)
  (Seed.left_cut _ _ v)(Seed.right_cut _ _ v)left right).
Qed.
Theorem equation G e x y (h:inputs G e)(space:derives G(Le(OperandScope.price(Add(e 11)(e 14)))(RoundFunds.basis(e 0))))
 (lc:derives G(selected e(e 17)x))(rc:derives G(selected e(e 18)y)):
 derives G(ticket e x y).
Proof.
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G(RoundFunds.basis(e 0))(Succ(RoundFunds.basis(e 0))))|].
 match goal with |-derives (?F::?I) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G F);pose proof(and_right _ _ _(here I F))as m end.
 unfold shift_term,RoundFunds.basis in m;rewrite ArithmeticTermTowerBounds.iterate_rename in m.
 pose proof(mv _ lc)as left;pose proof(mv _ rc)as right;rewrite erases_ren,ArithmeticTermTowerBounds.iterate_rename in left,right.
 pose proof(mv _ space)as price;cbn[rename_formula]in price;unfold RoundFunds.basis in price;rewrite OperandScope.price_ren,ArithmeticTermTowerBounds.iterate_rename in price.
 unfold shift_formula;rewrite ticket_ren.
 exact(at_basis _ (act S e)(Var 0)_ _ (Seed.move _ _ _ _ mv h)price m left right).
Qed.
Print Assumptions equation.
