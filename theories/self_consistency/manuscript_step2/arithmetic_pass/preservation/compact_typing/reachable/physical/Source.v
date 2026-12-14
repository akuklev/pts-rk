(** Keep the two compact children and their actual link across allocation of
    the operand donor. The original shortened operand seeds that allocation. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticSuccessorDeductions ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require PassRows DegreeProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require LabelViews.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptOperandWeakening Require Result Conversion.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptDeletionWalk Require Import Services.
From ManuscriptCompactHit Require Shared Joint Prepared.
From ManuscriptPositiveRouting Require Principal.
From ManuscriptReachPrincipal Require PrincipalBody AtLink RootTest.
From ManuscriptReachSetup Require Source Endpoint.
From ManuscriptReachOperand Require Root Guard.
From ManuscriptReachPrice Require Geometry.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Lemma tables_move G J f(m:moves G J f)B R H K PH (src:Shared.tables G B R H K PH):
 Shared.tables J(rn f B)(rn f R)(rn f H)(rn f K)(rn f PH).
Proof.
 destruct src as [[[raw six] lab] pass];repeat split.
 - pose proof(m _ raw)as h;rewrite model_rename in h;exact h.
 - pose proof(m _ six)as h;rewrite TypingViews.model_ren in h;exact h.
 - pose proof(m _ lab)as h;rewrite Conversion.labels_ren in h;exact h.
 - pose proof(m _ pass)as h;rewrite PassRows.table_ren in h;exact h.
Qed.
Lemma physical_ren B R H K PH a degree f:rename_formula f(RootTest.physical B R H K PH a degree)=
 RootTest.physical(rn f B)(rn f R)(rn f H)(rn f K)(rn f PH)(act f a)(rn f degree).
Proof.
 unfold RootTest.physical,Joint.evidence,DegreeProgram.link;cbn [rename_formula];
 rewrite !fact_rename,!Result.pair_ren,Principal.product_ren;unfold AtLink.key,PrincipalBody.key;
 rewrite LabelViews.code_ren;reflexivity.
Qed.
Lemma operand G p next B R H K PH a degree (tables:Shared.tables G B R H K PH)
 (bank:Prepared.bank G p next)(paid:Endpoint.prices G p B)
 (evidence:derives G(RootTest.physical B R H K PH a degree)):
 derives G(typed(p 0)(p 1)(a 0)(a 1)(a 2)(a 22)(a 16)(a 5)(a 11)).
Proof.
 destruct tables as [[[raw six] lab] pass].
 pose(val:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ evidence)))).
 pose(bs:=Endpoint.six_width _ _ _ paid).
 assert(br:derives G(Le B(p 3))).
 { rewrite(Endpoint.raw_width _ _ _ paid),bs;apply (ArithmeticTermTowerBounds.increasing 112). }
 pose(dst:=model_at(raw_banks _ p(Prepared.fixed _ _ _ bank))0 ltac:(cbn;auto)).
 exact(ManuscriptRoundPropagation.Bank.copy_fact G TypingProgram.program B(p 0)R(p 2)(Succ B)(Succ(p 3))H(p 1)
  ArithmeticCheckerProgram.Rule _ ltac:(rewrite bs;apply reflexive)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ br)
  (ArithmeticModelCarrier.original_included _ _ _ _ _ br raw dst)six(Prepared.old_six _ _ _ bank)(and_left _ _ _ val)).
Qed.
Lemma installed_prices G J f (m:moves G J f) p B P K (paid:Endpoint.prices G p B):
 Endpoint.prices J(Root.install(act f p)P K)(rn f B).
Proof.
 destruct paid as [same raw labels small rawfits sixfee rawfee labfee frame];constructor.
 - change(rn f(p 0)=rn f B);rewrite same;reflexivity.
 - change(rn f(p 3)=ManuscriptReachSetup.Source.wide(rn f(p 0)));rewrite raw,ManuscriptReachSetup.Source.wide_ren;reflexivity.
 - change(rn f(p 18)=rn f B);rewrite labels;reflexivity.
 - exact(m _ small).
 - exact(m _ rawfits).
 - exact(m _ sixfee).
 - exact(m _ rawfee).
 - exact(m _ labfee).
 - pose proof(m _ frame)as h;rewrite Geometry.frame_ren in h;exact h.
Qed.
