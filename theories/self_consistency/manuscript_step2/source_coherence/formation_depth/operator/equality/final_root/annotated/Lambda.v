(** Write both fully annotated lambda erasures at different domains. Only
    the signed body is lifted. The two real domain erasures fund the two
    literal erase_lam instructions. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalConv Require Evidence.
From ManuscriptArithmeticElaboration Require NumericFormation.
From ManuscriptOuterNodes Require ErasedLambda.
From ManuscriptUntaggedEquality Require Import Sites Congruence.
From ManuscriptUntaggedEquality Require SourceRoom StagePrices.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require AgreementRebase.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation er V H n t x:=(fact H(Succ V)Code[n;t;x]).
Local Abbreviation lam:=TypingProgram.lam.
Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).

Lemma code G S H W R V K n A B x y
 (src:derives G(six S H W R))(dst:derives G(six V K W R))(raw:derives G(model W R(Succ W)))
 (fee:le G(it 256 S)V)(domain:derives G(er S H n A x))(body:derives G(er S H(Succ n)B y)):
 derives G(er V K n(lam A B)(lam dummy y)).
Proof.
 pose(a:=NumericFormation.registers[n;A;B;x;y]).
 pose(grow:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G S)fee).
 pose(copy:=fun xs=>AgreementRebase.store G W R S H W R V K Code xs raw raw (reflexive _ _)src dst grow).
 assert(fit:forall i,le G(a i)S).
 { intros [|[|[|[|[|i]]]]];unfold a,NumericFormation.registers;cbn[nth];first[
    exact(Payment.within _ _ _ _ _ 0 domain)|exact(Payment.within _ _ _ _ _ 1 domain)|
    exact(Payment.within _ _ _ _ _ 1 body)|exact(Payment.within _ _ _ _ _ 2 domain)|
    exact(Payment.within _ _ _ _ _ 2 body)|destruct i;apply zero]. }
 eapply (TypingRows.install _ _ _ _ _ TypingProgram.erase_lam a).
 - exact dst.
 - intros i _;exact(transitive _ _ _ _ (fit i)grow).
 - exact(and_intro _ _ _ (copy _ domain)(and_intro _ _ _ (copy _ body)(eq_reflexivity _ _))).
 - apply eq_reflexivity.
 - apply eq_reflexivity.
 - apply(NumericFormation.price G TypingProgram.erase_lam a S V fit).
   eapply transitive;[|exact fee]. apply ArithmeticTermTowerBounds.height_monotone;abstract(vm_compute;lia).
Qed.

Theorem from_rows G S H W R V K n C D A B c d t u ed cap
 (raw:derives G(model W R(Succ W)))(src:derives G(six S H W R))(dst:derives G(six V K W R))
 (raw_fee:le G(it 512 S)W)(six_fee:le G(it 1536 S)V)
 (domL:derives G(er S H n C c))(domR:derives G(er S H n D d))
 (body:derives G(Evidence.rows S H cap(Succ n) A B t u ed)):
 derives G(Evidence.packet V K V n(lam C A)(lam D B)).
Proof.
 pose(bound:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 1536 ltac:(lia) G S)six_fee).
 pose(L:=code _ _ _ _ _ _ _ _ _ _ _ _ src dst raw bound domL(and_left _ _ _ body)).
 pose(b:=and_right _ _ _ body).
 pose(R0:=code _ _ _ _ _ _ _ _ _ _ _ _ src dst raw bound domR(and_left _ _ _ b)).
 pose(pr:=and_right _ _ _ b). pose(h:=Sites.put G S H cap (Succ n)t u ed(and_right _ _ _ pr)(and_left _ _ _ pr)).
 pose(rfee:=transitive _ _ _ _ (StagePrices.local_price G false StagePrices.binder S)raw_fee).
 pose(vfee:=transitive _ _ _ _ (StagePrices.local_price G true StagePrices.binder S)six_fee).
 pose(digits:=transitive _ _ _ _ (SourceRoom.scope_digits G S)
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 21 512 ltac:(lia) G S)raw_fee)).
 pose(sc:=ErasedLambda.dummy_scope G W R S n raw(Payment.within _ _ _ _ _ 0 domL)rfee digits).
 pose(signed:=under_lambda G S H W R V K n cap t u src dst raw rfee vfee sc h).
 eapply(Sites.take _ _ _ _ _ _ _ _ signed);intros J f ep m _ eqn.
 rewrite Evidence.moved.
 pose proof(m _ L)as l;pose proof(m _ R0)as r;rewrite fact_rename in l,r;cbn [map]in l,r.
 exact(Evidence.put _ _ _ _ _ _ _ _ _ ep l r eqn(Payment.within _ _ _ _ _ 1 eqn)).
Qed.
Print Assumptions from_rows.
