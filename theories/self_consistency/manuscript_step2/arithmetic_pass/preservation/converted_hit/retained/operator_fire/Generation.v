(** Compare the whole product exposed at the selected operator body, then
    project both fields while retaining that body's certificate number. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticCallBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptConvertedOperator Require Path.
From ManuscriptPositiveDescent Require TypedCap.
From ManuscriptHitGeneration Require Principal Tables.
From ManuscriptFiringDomain Require Funding.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptErasureLifting Require Donor.
From ManuscriptPricedSpine Require Whole ProductPath.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedGeneration Require State.
From ManuscriptRetainedOperator Require Ends.
From ManuscriptRetainedOperatorSpine Require Spine.
From ManuscriptRetainedOperatorFire Require Witness Projection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ErasureFunctionViews.acted.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma comparison G e a h O H B x y t (input:State.request G e a h)
 (raw:derives G(model(State.stage e)O(Succ(State.stage e))))
 (six:derives G(TypingProgram.model(State.stage e)O(Succ(State.stage e))H))
 (selected:derives G(Path.evidence e(a 10)B(State.full a)x y t)):
 derives G(ProductPath.path(State.stage e)H(e 6)(a 10)(Path.principal e B)(State.full a)).
Proof.
 pose(z:=Add(Tables.seed e)(e 15)).
 pose(top:=ArithmeticAdditionCancellation.extend_right G(Tables.seed e)(e 15)).
 pose(vc:=transitive _ _ _ _ (fst(fst(Tables.prices G e)))top).
 pose(wc:=transitive _ _ _ _ (snd(fst(Tables.prices G e)))top).
 pose(tab:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G(Tables.seed e)(e 15))
  (ArithmeticTermTowerBounds.increasing 1026 G z)).
 exact(Whole.comparison G e z(State.stage e)O H(a 10)(State.full a)B x y t(State.models input)
   raw six vc wc(reflexive _ _)tab(and_left _ _ _(State.operator input))selected).
Qed.
Theorem at_stage G e a h U P K L O H M k (input:State.request G e a h)
 (dst:Receiver.worlds G U P K L)(fee:le G(State.width e h)U)
 (raw:derives G(model(State.stage e)O(Succ(State.stage e))))
 (six:derives G(TypingProgram.model(State.stage e)O(Succ(State.stage e))H))
 (ends:derives G(Ends.at_ M(a 10)k)):derives G(Witness.result e a U K L h k).
Proof.
 eapply(Spine.at_bound G e(a 10)(State.full a)(Q h)M k _ (State.models input)
   (State.operator input)ends(State.opfit input)(State.caller input)).
 intros J f m B i j x y t body left ev;rewrite Witness.ren.
 pose(view:=State.move _ _ _ _ _ _ m input).
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 pose proof(m _ raw)as ro;rewrite model_rename,State.stage_ren in ro.
 pose proof(m _ six)as si;rewrite model_ren,State.stage_ren in si.
 unfold State.full in ev;rewrite Body.prod_ren in ev.
 eapply(Witness.put _ _ _ _ _ _ _ B).
 - eapply transitive;[|exact left]. apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound.
 - exact(Projection.products _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ view(Models.move _ _ _ _ _ _ _ _ _ m dst)
     cap ro si body left(comparison _ _ _ _ _ _ _ _ _ _ view ro si ev)).
Qed.
Theorem in_receiver G e a h U P K L M k (input:State.request G e a h)
 (dst:Receiver.worlds G U P K L)(fee:le G(State.width e h)U)(ends:derives G(Ends.at_ M(a 10)k)):
 derives G(Witness.result e a U K L h k).
Proof.
 eapply(Donor.aux G(State.stage e));intros J f m O H raw six;rewrite Witness.ren.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 pose proof(m _ ends)as key;rewrite Ends.at_ren in key.
 rewrite State.stage_ren in raw,six.
 exact(at_stage _ _ _ _ _ _ _ _ O H _ _ (State.move _ _ _ _ _ _ m input)
  (Models.move _ _ _ _ _ _ _ _ _ m dst)cap raw six key).
Qed.
Theorem from_models G e a h U P K L M k
 (raw:derives G(model(e 2)(e 3)(Succ(e 2))))(models:derives G(Body.models e))
 (op:derives G(Principal.operator e a))(arg:derives G(Principal.operand e a))
 (dn:derives G(fact(e 3)(Succ(e 2))Natural[a 4;a 8]))(cn:derives G(fact(e 3)(Succ(e 2))Natural[a 5;a 9]))
 (opfit:le G(a 10)(Q h))(argfit:le G(a 11)(Q h))(caller:le G(State.full a)(Q h))
 (dst:Receiver.worlds G U P K L)(fee:le G(State.width e h)U)(ends:derives G(Ends.at_ M(a 10)k)):
 derives G(Witness.result e a U K L h k).
Proof.
 eapply(Funding.prepare G e _ raw models);intros J f T m resources;rewrite Witness.ren.
 pose proof(m _ fee)as cap;cbn [rename_formula]in cap;rewrite State.width_ren in cap.
 pose proof(m _ op)as o;rewrite Principal.operator_ren in o.
 pose proof(m _ arg)as v;unfold Principal.operand in v;rewrite TypedCap.paired_ren in v.
 pose proof(m _ dn)as an;pose proof(m _ cn)as bn;rewrite fact_rename in an,bn.
 pose proof(m _ caller)as c;cbn [rename_formula]in c;unfold State.full in c;rewrite Body.prod_ren in c.
 pose proof(m _ ends)as key;rewrite Ends.at_ren in key.
 exact(in_receiver J(Funding.spine(act f e)T)(act f a)(rn f h)(rn f U)(rn f P)(rn f K)(rn f L)(rn f M)(rn f k)
  (State.Build_request _ _ _ _ resources o v an bn(m _ opfit)(m _ argfit)c)
  (Models.move _ _ _ _ _ _ _ _ _ m dst)cap key).
Qed.
Print Assumptions at_stage.
Print Assumptions in_receiver.
Print Assumptions from_models.
