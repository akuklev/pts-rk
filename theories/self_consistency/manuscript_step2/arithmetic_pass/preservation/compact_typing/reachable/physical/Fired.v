(** Execute the guarded deletion on an actual flag-one link whose operator
    certificate is an abstraction. The body, its label and its classifier are
    all read or substituted in the installed tables. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction.
From ManuscriptCompactHit Require Prepared Shared.
From ManuscriptDeletionAllocation Require Tables.
From ManuscriptReachSetup Require Endpoint Standalone.
From ManuscriptReachPrincipal Require RootTest.
From ManuscriptReachRoot Require Layout.
From ManuscriptReachPrice Require Geometry.
From ManuscriptReachOperand Require Guard Root Concrete Standalone.
From ManuscriptReachDeletion Require Contract.
From ManuscriptReachPhysical Require Statement Source.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Theorem contract G p next B R H K PH a degree (tables:Shared.tables G B R H K PH)
 (bank:Prepared.bank G p next)(paid:Endpoint.prices G p B)(window:derives G(Le(p 20)(p 21)))
 (hit:derives G(RootTest.physical B R H K PH a degree)):derives G(Statement.result p a).
Proof.
 pose(short:=Source.operand _ _ _ _ _ _ _ _ _ _ tables bank paid hit).
 eapply(ManuscriptReachOperand.Standalone.start G p next _ _ _ _ _ _ _ _ bank short).
 intros J f m P Q;cbv zeta;intros installed donor.
 pose(bp:=Root.install(act f p)P Q).
 pose proof(m _ hit)as present;rewrite Source.physical_ren in present.
 pose(prices:=Source.installed_prices _ _ _ m _ _ P Q paid).
 eapply(RootTest.joint J bp(rn f next)_ _ _ _ _ (act f a)(rn f degree)_
  (Source.tables_move _ _ _ m _ _ _ _ _ tables)installed prices(m _ window)present).
 intros I g l hb T;cbv zeta;intros check old operand cut fits.
 rewrite !Statement.result_ren.
 apply(Statement.put I(act g(act f p))(act g(act f a))hb T fits cut).
 pose proof(l _ (Endpoint.geometry _ _ _ prices))as frame;rewrite Geometry.frame_ren in frame.
 apply(Contract.use I(act g bp)(rn g(rn f next)) (RootTest.layout(act g(act f a))hb T)
   (Concrete.move_bank _ _ _ _ _ l installed) frame check).
 pose(w:=fun i=>if Nat.eqb i 1 then rn f(a 0) else rn f(a 16)).
 pose proof(l (Guard.at_request bp(fun _=>Zero)w) donor)as held;rewrite Guard.ren in held;exact held.
Qed.

(** Allocate the entire bank at the compact input width. The caller receives
    the exact bank, its scheduled widths, and the bounded result in it. *)
Theorem from_joint G B R H K PH a degree Z (tables:Shared.tables G B R H K PH)
 (hit:derives G(RootTest.physical B R H K PH a degree))
 (use:forall J f,moves G J f->forall p,p 30=ManuscriptReachSetup.Standalone.middle(rn f B)->
  Endpoint.prices J p(rn f B)->ManuscriptReachSetup.Standalone.destination p->
  Prepared.bank J p(Tables.bill(p 30))->derives J(Statement.result p(act f a))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(ManuscriptReachSetup.Standalone.prepare G B Z);intros J f m p mid paid dst bank raw recv.
 apply(use J f m p mid paid dst bank).
 eapply(contract J p _ (rn f B) _ _ _ _ (act f a)(rn f degree)
  (Source.tables_move _ _ _ m _ _ _ _ _ tables)bank paid).
 - rewrite(ManuscriptReachSetup.Standalone.credit_width _ dst);apply reflexive.
 - pose proof(m _ hit)as e;rewrite Source.physical_ren in e;exact e.
Qed.
Print Assumptions contract.
Print Assumptions from_joint.
