(** Allocate the compact source row and the substitution machine inside EA.
    The destination raw and six tables are the caller's actual tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticCallBounds.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptPassSignedCut Require PaidStep.
From ManuscriptPassSignedWalk Require Allocation.
From ManuscriptSignedSubstitution Require Allocate Fold.
From ManuscriptPhysicalSigned Require Recovery WalkRoom PhysicalCuts Site.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition auxiliary G b e P B K (s:Site.site G b e)
 (src:derives G(raw(e 0)P))(basis:derives G(raw(WalkRoom.basis(e 0))B))
 (compact:derives G(six(WalkRoom.compact(e 0))K(e 0)P)):derives G(Site.answer b e).
Proof.
 destruct s as [orig old dest joint m0 ml mr kn scope row left right phys sz path bound rw tv].
 pose(eq0:=Recovery.copy G b (e 1)(e 2)(e 3)(e 4)(e 23)P(WalkRoom.compact(e 0))K(e 0)
  (Succ(e 15))(e 18)(e 19)(e 20)orig old src compact(reflexive _ _)sz path phys row).
 pose(z:=WalkRoom.layout(e 0)K P B(e 5)(e 6)(e 7)(e 8)(e 15)(e 17)).
 pose(fees:=WalkRoom.paid G(e 0)K P B(e 5)(e 6)(e 7)(e 8)(e 15)(e 17)compact src basis dest joint rw tv).
 pose(ns:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(Envelope.level _ _ _ _ phys))sz).
 pose(zsc:=WalkRoom.recover_scope _ _ _ _ _ _ _ m0 basis ns bound scope).
 eapply(Allocation.open_tables G z(e 16)_ fees kn zsc).
 intros J f R T U Q D mv machine fixed state;unfold Site.answer;rewrite PaidStep.ticket_ren.
 pose proof(mv _ eq0)as given;rewrite fact_rename in given.
 pose proof(mv _ ml)as m1;pose proof(mv _ mr)as m2;rewrite model_rename in m1,m2.
 pose proof(mv _ left)as l;pose proof(mv _ right)as r;rewrite fact_rename in l,r.
 exact(PhysicalCuts.signed J machine b(rn f(e 18))(rn f(e 15))(rn f(e 16))Zero(rn f(e 17))
  (rn f(e 19))(rn f(e 20))(rn f(e 21))(rn f(e 22))_ _ _ _ fixed given state m1 m2 l r).
Qed.
Lemma with_raw G b e P B(s:Site.site G b e)(src:derives G(raw(e 0)P))(basis:derives G(raw(WalkRoom.basis(e 0))B)):
 derives G(Site.answer b e).
Proof. eapply ex_elim;[exact(TypingProgram.build G(WalkRoom.compact(e 0))P(Succ(e 0)))|].
 match goal with |-derives (?F::?I) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G F);
 pose proof(and_right _ _ _(here I F))as six_model end.
 unfold shift_formula;rewrite Site.answer_ren.
 unfold shift_term,WalkRoom.compact in six_model;rewrite ArithmeticTermTowerBounds.iterate_rename in six_model.
 pose proof(mv _ src)as m;pose proof(mv _ basis)as n;rewrite model_rename in m,n;
 unfold WalkRoom.basis in n;rewrite ArithmeticTermTowerBounds.iterate_rename in n.
 exact(auxiliary _ _ _ _ _ _ (Site.move _ _ _ _ _ mv s)m n six_model).
Qed.
Theorem from_rows G b e(s:Site.site G b e):derives G(Site.answer b e).
Proof.
 eapply(Allocate.donors G(e 0)(WalkRoom.basis(e 0)));intros J f mv P B orig basis.
 rewrite Site.answer_ren. unfold WalkRoom.basis in basis;rewrite ArithmeticTermTowerBounds.iterate_rename in basis.
 exact(with_raw _ _ _ _ _ (Site.move _ _ _ _ _ mv s)orig basis).
Qed.
Print Assumptions from_rows.
