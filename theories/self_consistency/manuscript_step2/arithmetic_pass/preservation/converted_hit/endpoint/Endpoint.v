(** The local firing rule in bounded object arithmetic. The stronger
    conclusion stores the signed equation for the whole application in
    the very same table which types its output. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptHitCommon Require Receiver Edge.
From ManuscriptConvertedHit Require Case.
From ManuscriptHitPacket Require Answer.
From ManuscriptHitBound Require Height.
From ManuscriptHitEndpoint Require Preservation.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation act f:=(mapped(rename_term f)).
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition result both (e a:env):=ManuscriptHitPacket.Answer.result both(ManuscriptHitBound.Height.width e)(e 6)(e 7)(e 8)
 (a 7)(a 8)(a 15)(a 14)(a 19)(a 16).
Theorem construct G both e a (s:ManuscriptConvertedHit.Case.site G e a)(op:derives G(Preservation.extra both e a)):
 derives G(result both e a).
Proof.
 eapply(Receiver.allocate G (ManuscriptHitBound.Height.width e));intros J f m P H K rp hp kp dst.
 unfold result;rewrite ManuscriptHitPacket.Answer.result_ren,ManuscriptHitBound.Height.width_ren.
 rewrite ManuscriptHitBound.Height.width_ren in rp,hp,kp,dst.
 pose proof(m _ op)as edge;rewrite Preservation.extra_ren in edge.
 pose(both_rows:=Preservation.at_receiver J both(act f e)(act f a)_ P H K
  (ManuscriptConvertedHit.Case.move _ _ _ _ _ m s)edge dst(reflexive _ _)).
 exact(ManuscriptHitPacket.Answer.put _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst rp hp kp(and_left _ _ _ both_rows)(and_right _ _ _ both_rows)).
Qed.
Definition inference both (z:env):=let e:=z in let a:=fun i=>z(10+i)in
 Imp(ManuscriptConvertedHit.Case.input e a)(Imp(Preservation.extra both e a)(result both e a)).
Definition sentence both:=ArithmeticQuantifierBlocks.alls 30(inference both Var).
Theorem matrix both z:bounded(inference both z).
Proof. apply bounded_imp;[apply ManuscriptConvertedHit.Case.small|]. apply bounded_imp;[destruct both;[apply ManuscriptHitCommon.Edge.small|apply bounded_eq]|apply ManuscriptHitPacket.Answer.small]. Qed.
Theorem universal both:derives nil(sentence both).
Proof. do 30 apply all_intro;apply imp_intro,imp_intro.
 exact(construct _ both Var(fun i=>Var(10+i))(ManuscriptConvertedHit.Case.unpack _ _ _(under _ _ _ (here _ _)))(here _ _)).
Qed.
Print Assumptions construct.
Print Assumptions matrix.
Print Assumptions universal.
