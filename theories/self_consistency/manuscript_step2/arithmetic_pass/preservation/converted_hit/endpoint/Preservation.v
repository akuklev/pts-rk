(** Combine the two recursive child results at the caller's original
    dependent type, using the exact wires returned by the firing row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPrincipalLambda Require Body.
From ManuscriptFiringDomain Require Operand.
From ManuscriptReachSetup Require Models.
From ManuscriptHitCommon Require Receiver Edge.
From ManuscriptConvertedHit Require Case.
From ManuscriptHitPacket Require Answer.
From ManuscriptHitBound Require Height.
From ManuscriptHitGeneration Require Endpoint Report Tables.
From ManuscriptHitDelivery Require Delivery.
From ManuscriptHitSubject Require Subject.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition extra both (e a:env):=if both:bool then ManuscriptConvertedHit.Case.operator_edge e a else Eq Zero Zero.
Definition post both U H K (e a:env):=
 And(Operand.held U H K(e 6)(e 7)(e 8)(a 7)(a 8)(a 15)(a 14))
    (Answer.subject both U H(e 6)(a 19)(a 16)(a 7)).
Lemma extra_ren both e a f:rename_formula f(extra both e a)=extra both(act f e)(act f a).
Proof. destruct both;[apply Edge.path_ren|reflexivity]. Qed.
Lemma post_ren both U H K e a f:rename_formula f(post both U H K e a)=
 post both(rn f U)(rn f H)(rn f K)(act f e)(act f a).
Proof. unfold post;cbn [rename_formula];rewrite Operand.held_ren;destruct both;[|reflexivity].
 unfold Answer.subject;rewrite Edge.path_ren;unfold TypingProgram.ap;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
Theorem reported G both e a p r U P H K (s:ManuscriptConvertedHit.Case.site G e a)
 (bank:Tables.bank G e p)(out:derives G(Report.result(Delivery.fields e a p)r))
 (op:derives G(extra both e a))(dst:Receiver.worlds G U P H K)
 (fee:derives G(Le(Height.width e)U)):derives G(post both U H K e a).
Proof.
 apply and_intro.
 - exact(Delivery.from_result G e a p r U P H K s bank out dst
   (transitive _ _ _ _ (Height.contract G e)fee)).
 - destruct both;[|apply eq_reflexivity]. pose(src:=ManuscriptConvertedHit.Case.source s).
   pose(old:=transitive _ _ _ _ (Tables.to_stage G e)(Tables.to_width G e)).
   pose(rr:=and_right _ _ _ out). pose(cuts:=and_right _ _ _ rr).
   pose(shape:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ cuts))))).
   apply(Subject.from_hit G (Tables.width e)(e 2)(e 3)(e 0)(e 1)(Tables.raw_width e)(p 0)U P U H
     (e 6)(a 19)(a 16)(a 3)(r 0)(r 1)(a 5)(a 7)
     (Models.raw src)(Models.six src)(Tables.raw bank)(Models.raw dst)(Models.six dst)
     (transitive _ _ _ _ (snd(fst(Tables.prices G e)))old)
     (transitive _ _ _ _ (fst(fst(Tables.prices G e)))old)
     (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 36 G(Tables.raw_width e))(Tables.to_width G e))
     (transitive _ _ _ _ (Height.subject_raw G e)fee)(transitive _ _ _ _ (Height.subject G e)fee)
     shape(and_left _ _ _ cuts)op(ManuscriptConvertedHit.Case.argument_path s)).
Qed.
Theorem at_receiver G both e a U P H K (s:ManuscriptConvertedHit.Case.site G e a)(op:derives G(extra both e a))
 (dst:Receiver.worlds G U P H K)(room:derives G(Le(Height.width e)U)):
 derives G(post both U H K e a).
Proof.
 pose(src:=ManuscriptConvertedHit.Case.source s).
 eapply(ManuscriptHitGeneration.Endpoint.visit G e(a 17)(a 18)(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)
   (a 9)(a 10)(a 11)(a 12)(a 13)(a 14)_
   (and_intro _ _ _ (Models.six src)(Models.labels src))(Models.raw src)(@ManuscriptConvertedHit.Case.machine G e a s)
   (@ManuscriptConvertedHit.Case.fires G e a s)(@ManuscriptConvertedHit.Case.operator G e a s)(@ManuscriptConvertedHit.Case.operand G e a s)(@ManuscriptConvertedHit.Case.domain_grade G e a s)(@ManuscriptConvertedHit.Case.family_grade G e a s)).
 intros J f m p r bank out;rewrite post_ren.
 pose proof(m _ op)as edge;rewrite extra_ren in edge.
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;rewrite Height.width_ren in fee.
 exact(reported J both(act f e)(act f a)p r _ _ _ _ (ManuscriptConvertedHit.Case.move _ _ _ _ _ m s)
   bank out edge(Models.move _ _ _ _ _ _ _ _ _ m dst)fee).
Qed.
Print Assumptions at_receiver.
