(** Select the principal result of a marked beta link when the old body
    is accepted by the four-clause retained-key checker. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachRoot Require Layout.
From ManuscriptPricedDeletion Require Ledger Rows.
From ManuscriptRetainedRoot Require Cuts Bank Fund Root.
From ManuscriptRetainedRecursive Require Step.
From ManuscriptRetainedDomain Require Domain.
From ManuscriptRetainedWalk Require Access Walk.
From ManuscriptRetainedGeneral Require Initial Membership Readback.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Definition use := Readback.use.

Theorem from_funded G p a M d h Z (site:Fund.data G p a(Readback.price d h))
 (good:derives G(Domain.good M(a 5)))(paid:Ledger.inputs G a d h)
 (out:Cuts.paid G a(Ledger.payload d h))(go:use G a d h Z):derives G Z.
Proof.
 pose(pp:=Initial.params p M).
 pose(data:=Initial.root G p a M _ site);pose(price:=Initial.prices G p a M d h site paid out).
 assert(member:derives G(Access.good Membership.predicate pp(Layout.coords a 0))).
 { rewrite Membership.literal;exact good. }
 pose(selected:=Walk.run Membership.predicate Membership.laws G pp(Layout.coords a)(Layout.request p a)
  (Double.score d h)h data price (Initial.window G p(Fund.fixed _ _ _ _ site)) member).
 exact(Readback.publish G p a d h Z (Fund.receiver _ _ _ _ site)(Fund.cut _ _ _ _ site)selected go).
Qed.

Theorem from_bank G p a M d h Z (bank:Bank.site G p a(Readback.price d h))
 (good:derives G(Domain.good M(a 5)))(paid:Ledger.inputs G a d h)
 (out:Cuts.paid G a(Ledger.payload d h))(go:use G a d h Z):derives G Z.
Proof.
 eapply(Fund.start G p a(Readback.price d h)Z bank);intros J f mv dest ready.
 pose proof(mv _ good)as member;rewrite Domain.good_ren in member.
 exact(from_funded J dest(act f a)(rn f M)(rn f d)(rn f h)_ ready member
  (Ledger.move _ _ _ _ _ _ mv paid)(Root.paid_move _ _ _ _ _ _ mv out)(Readback.move _ _ _ _ _ _ _ mv go)).
Qed.

Theorem from_cuts G W R V H L K CW CR a M d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (cuts:derives G(Computation.old_cuts CW CR a))(good:derives G(Domain.good M(a 5)))
 (paid:Ledger.inputs G a d h)(out:Cuts.paid G a(Ledger.payload d h))(go:use G a d h Z):derives G Z.
Proof.
 eapply(Bank.prepare G W R V H L K CW CR a(Readback.price d h)Z source body operand raw cuts).
 intros J f mv p bank;pose proof(mv _ good)as member;rewrite Domain.good_ren in member.
 exact(from_bank J p(act f a)(rn f M)(rn f d)(rn f h)_ bank member(Ledger.move _ _ _ _ _ _ mv paid)
  (Root.paid_move _ _ _ _ _ _ mv out)(Readback.move _ _ _ _ _ _ _ mv go)).
Qed.

Theorem from_link G W R V H L K CW CR PW PH degree annotation a M d h Z
 (source:Models.models G W R V H L K)(body:derives G(Computation.old_body V H L K a))
 (operand:derives G(Computation.old_operand V H L K a))(raw:derives G(model CW CR(Succ CW)))
 (pass:derives G(DegreeProgram.table PW CW CR PH))(link:derives G(Cuts.hit PW PH degree annotation a))
 (good:derives G(Domain.good M(a 5)))(paid:Ledger.inputs G a d h)(go:use G a d h Z):derives G Z.
Proof.
 eapply(Cuts.from_link G W R V H L K CW CR PW PH degree annotation a d h Z source body operand raw pass link paid).
 intros J f mv T U P z orig rows cap.
 pose proof(mv _ good)as member;rewrite Domain.good_ren in member.
 pose proof(mv _ body)as par;rewrite Computation.old_body_ren in par.
 pose proof(mv _ operand)as arg;rewrite Computation.old_operand_ren in arg.
 assert(bills:Ledger.inputs J z(rn f d)(rn f h)).
 { destruct(Ledger.move _ _ _ _ _ _ mv paid);constructor;assumption. }
 exact(from_cuts J _ _ _ _ _ _ U P z(rn f M)(rn f d)(rn f h)_
  (Models.move _ _ _ _ _ _ _ _ _ mv source)par arg orig rows member bills cap
  (Readback.move _ _ _ _ _ _ _ mv go)).
Qed.
Print Assumptions from_link.
