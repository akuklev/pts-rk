(** Physical input to the signed transformation. Old models can be wider
    than the slot digit. Each of the two substituted endpoints has its own donor. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptPassSignedCut Require PaidStep.
From ManuscriptSignedSubstitution Require Fold.
From ManuscriptPhysicalSigned Require WalkRoom Envelope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation acted f e:=(RoundLogic.mapped (rn f) e).
Record site G (b:bool)(e:RoundLogic.env):Type:=Site {
 source_raw:derives G(raw(e 3)(e 4)); source_six:derives G(six(e 1)(e 2)(e 3)(e 4));
 target_raw:derives G(raw(e 5)(e 6)); target_six:derives G(six(e 7)(e 8)(e 5)(e 6));
 operand_model:derives G(raw(e 9)(e 10)); left_model:derives G(raw(e 11)(e 12)); right_model:derives G(raw(e 13)(e 14));
 cutoff:derives G(Le(e 16)(e 15)); scoped:derives G(fact(e 10)(Succ(e 9))Scope[e 15;e 17]);
 written:derives G(fact(e 2)(Succ(e 1))(Fold.opcode_of b)[Succ(e 15);e 18;e 19;e 20]);
 left_cut:derives G(fact(e 12)(Succ(e 11))Substitute[e 16;e 17;e 19;e 21]);
 right_cut:derives G(fact(e 14)(Succ(e 13))Substitute[e 16;e 17;e 20;e 22]);
 physical:derives G(Le(Add(Succ(e 15))(e 18))(e 23)); size:derives G(Le(e 23)(e 0));
 route:derives G(Envelope.route(e 3)(e 23)(e 0)); operand_size:derives G(Le(e 17)(e 0));
 raw_room:derives G(Le(WalkRoom.raw_floor(e 0))(e 5)); six_room:derives G(Le(WalkRoom.six_floor(e 0))(e 7))
}.
Definition answer b (e:RoundLogic.env):=PaidStep.ticket(Fold.opcode_of b)(e 7)(e 8)(WalkRoom.charge(e 0))(e 18)(e 15)(e 21)(e 22).
Lemma answer_ren b e f:rename_formula f(answer b e)=answer b(acted f e).
Proof. unfold answer,WalkRoom.charge;rewrite PaidStep.ticket_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Definition move G J f b e (mv:ArithmeticSourceModelWitnesses.extends G J f)(s:site G b e):site J b(acted f e).
Proof. destruct s. constructor;match goal with
 | h:derives G _ |- _=> first[let v:=fresh in pose proof(mv _ h)as v;
 unfold Envelope.route,Envelope.raw_width,WalkRoom.raw_floor,WalkRoom.six_floor in v;
 rewrite ?model_rename,?model_ren,?fact_rename in v;cbn[rename_formula rename_term map]in v;
 rewrite ?ArithmeticTermTowerBounds.iterate_rename in v;exact v]
 end.
Qed.
