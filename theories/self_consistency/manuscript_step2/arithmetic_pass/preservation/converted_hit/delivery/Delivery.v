(** Deliver a generation report at the physical output, caller's result
    classifier and caller's output grade in the supplied destination. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptFiringDomain Require Operand.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptHitGeneration Require Tables Report Family.
From ManuscriptHitCommon Require Receiver.
From ManuscriptConvertedHit Require Case.
From ManuscriptHitDelivery Require Stage Install.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition fields:=Stage.fields.
Definition width:=Stage.width.
Definition width_ren:=Stage.width_ren.
Theorem derive G e a p r U P H K (site:Case.site G e a)(bank:Tables.bank G e p)
 (body:derives G(Report.body(fields e a p)r))(operand:derives G(Report.operand(fields e a p)r))
 (subject:derives G(Report.cut(fields e a p)(a 5)(r 1)(a 7)))
 (marks:derives G(Report.cut(fields e a p)(a 6)(r 2)(a 8)))
 (domain_grade:derives G(Eq(a 13)(r 4)))(body_grade:derives G(Eq(a 14)(r 5)))
 (comparison:derives G(Family.comparison(Tables.width e)(p 2)(e 6)(r 3)(a 12)))
 (dest:Receiver.worlds G U P H K)(room:derives G(Le(width e)U)):
 derives G(Operand.held U H K(e 6)(e 7)(e 8)(a 7)(a 8)(a 15)(a 14)).
Proof.
 pose(args:=Stage.layout e a r).
 assert(new_body:derives G(Computation.old_body(Tables.width e)(p 2)(Tables.width e)(p 3)args)).
 { eapply Install.regrade;[exact body_grade|exact body]. }
 change(derives G(Computation.old_operand(Tables.width e)(p 2)(Tables.width e)(p 3)args))in operand.
 eapply(Receiver.allocate G(Stage.stage e));intros J f m Q X M _ _ _ common.
 rewrite Stage.stage_ren in common;rewrite Operand.held_ren.
 pose proof(m _ new_body)as b;pose proof(m _ operand)as u.
 rewrite Computation.old_body_ren,Tables.width_ren in b.
 rewrite Computation.old_operand_ren,Tables.width_ren in u.
 pose proof(m _ comparison)as bc;rewrite Family.comparison_ren,Tables.width_ren in bc.
 pose proof(m _ subject)as cs;pose proof(m _ marks)as ch.
 change(derives J(rename_formula f(Computation.cut(Tables.raw_width e)(p 0)(a 5)(r 1)(a 7))))in cs.
 change(derives J(rename_formula f(Computation.cut(Tables.raw_width e)(p 0)(a 6)(r 2)(a 8))))in ch.
 unfold Computation.cut in cs,ch;rewrite fact_rename in cs,ch;cbn [rename_term]in cs,ch;rewrite Tables.raw_ren in cs,ch.
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;rewrite width_ren in fee.
 exact(Install.inside J(act f e)(act f a)(act f p)(act f r)Q X M(rn f U)(rn f P)(rn f H)(rn f K)
  (Case.move _ _ _ _ _ m site)(Tables.move _ _ _ _ _ m bank)common
  (Models.move _ _ _ _ _ _ _ _ _ m dest)fee b u cs ch bc).
Qed.
Theorem from_result G e a p r U P H K(site:Case.site G e a)(bank:Tables.bank G e p)
 (report:derives G(Report.result(fields e a p)r))(dest:Receiver.worlds G U P H K)(room:derives G(Le(width e)U)):
 derives G(Operand.held U H K(e 6)(e 7)(e 8)(a 7)(a 8)(a 15)(a 14)).
Proof.
 eapply(derive G e a p r U P H K site bank);[ | | | | | | |exact dest|exact room];
 repeat first[exact(and_left _ _ _ report)|let tail:=fresh in pose proof(and_right _ _ _ report)as tail;clear report;rename tail into report].
Qed.
Print Assumptions from_result.
