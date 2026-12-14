(** Allocate the common raw and six-rule receiver and retain both models
    next to the bounded shifted erasure. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticLeastModelSubstitution
 ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticSourceModelWitnesses ArithmeticDomainSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptSignedShift Require Allocated.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptErasureShift Require Export Allocated.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation cap t:=(ArithmeticFiniteSetActions.capacity(Succ t)).
Definition input V H W R n k t y u:=And(model W R(Succ W))(And(TypingProgram.model V R(Succ W)H)
 (And(Le k n)(And(ErasureFunctionViews.erases V H n t y)(graph W R k t u)))).
Definition end_state U P L n k u y:=And(model U P(Succ U))(And(TypingProgram.model U P(Succ U)L)(written U P U L n k u y)).
Definition result z n k u y:=RoundLogic.locals 2(storage z)(end_state(Var 2)(Var 0)(Var 1)(Var 3)(Var 4)(Var 5)(Var 6))
 [receiver z;n;k;u;y](fun _=>Zero).
Lemma input_ren V H W R n k t y u f:rename_formula f(input V H W R n k t y u)=
 input(rn f V)(rn f H)(rn f W)(rn f R)(rn f n)(rn f k)(rn f t)(rn f y)(rn f u).
Proof. unfold input;cbn[rename_formula];rewrite model_rename,TypingViews.model_ren,ErasureFunctionViews.erases_ren,graph_ren;reflexivity. Qed.
Lemma written_sub U P T L n k u y f:subst_formula f(written U P T L n k u y)=written(st f U)(st f P)(st f T)(st f L)(st f n)(st f k)(st f u)(st f y).
Proof. unfold written,BEx,graph,ShiftFrame.raw,ErasureFunctionViews.erases;cbn [subst_formula];rewrite !fact_subst;
 cbn [map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma end_sub U P L n k u y f:subst_formula f(end_state U P L n k u y)=end_state(st f U)(st f P)(st f L)(st f n)(st f k)(st f u)(st f y).
Proof. unfold end_state,model,TypingProgram.model;cbn [subst_formula];rewrite written_sub,!ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.original_operator_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma room_ren z f:rn f(receiver z)=receiver(rn f z).
Proof. unfold receiver,Schedule.receiver,Schedule.shifts,Schedule.middle,start;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma storage_ren z f:rn f(storage z)=storage(rn f z).
Proof. unfold storage,Schedule.storage,Schedule.receiver,Schedule.shifts,Schedule.middle,start;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma result_ren z n k u y f:rename_formula f(result z n k u y)=result(rn f z)(rn f n)(rn f k)(rn f u)(rn f y).
Proof. unfold result;rewrite locals_ren,storage_ren;cbn [map];rewrite room_ren;reflexivity. Qed.
Lemma pack G z P L n k u y (p:derives G(Le P(cap(receiver z))))(l:derives G(Le L(cap(receiver z))))
 (D:derives G(end_state(receiver z)P L n k u y)):derives G(result z n k u y).
Proof. eapply(introduce _ _ _ _ _ _ (fun i=>nth i[P;L]Zero));[intros [|[|i]] lt;first[eapply transitive;[exact p|apply Schedule.table_room,reflexive]|
 eapply transitive;[exact l|apply Schedule.table_room,reflexive]|lia]|]. unfold RoundLogic.call;rewrite end_sub;exact D. Qed.
Local Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in take r].
Lemma finish G z V H W R P n k t y u(v:derives G(Le V z))(w:derives G(Le W z))
 (A:derives G(input V H W R n k t y u))(p:derives G(Le P(cap(receiver z))))
 (dst:derives G(model(receiver z)P(Succ(receiver z)))):derives G(result z n k u y).
Proof.
 eapply ex_elim;[exact(TypingProgram.build G(receiver z)P(Succ(receiver z)))|].
 match goal with |-derives (?F::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);
 pose proof(here J F)as one end. unfold shift_formula;rewrite result_ren.
 pose proof(m _ A)as old;rewrite input_ren in old. pose proof(m _ dst)as dt;rewrite model_rename in dt;cbn[rename_term]in dt;rewrite room_ren in dt.
 pose proof(m _ p)as pp;cbn[rename_formula rename_term]in pp;match type of pp with derives ?J _=>change(derives J (Le(rn S P)(cap(rn S(receiver z)))))in pp end;rewrite room_ren in pp.
 match type of one with derives ?J _=>change(derives J (And(Le(Var 0)(cap(rn S(receiver z))))(TypingProgram.model(rn S(receiver z))(rn S P)(Succ(rn S(receiver z)))(Var 0))))in one end;rewrite room_ren in one.
 apply(pack _ _ (rn S P)(Var 0));[exact pp|exact(and_left _ _ _ one)|].
 apply and_intro;[exact dt|apply and_intro;[exact(and_right _ _ _ one)|]].
 eapply(at_receiver _ (rn S V)(rn S H)(rn S W)(rn S R)(rn S z) _ _ _ _ _ _ (rn S t));
 [exact(m _ v)|exact(m _ w)|apply reflexive|apply reflexive|take old|take old|exact dt|take one|take old|take old|take old].
Qed.
Theorem construct G V H W R n k t y u(raw0:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (kn:derives G(Le k n))(c:derives G(ErasureFunctionViews.erases V H n t y))(s:derives G(graph W R k t u)):
 derives G(result(Add V W)n k u y).
Proof.
 assert(A:derives G(input V H W R n k t y u))by(repeat first[assumption|apply and_intro]).
 eapply(ManuscriptSignedShift.Allocated.raw_table G(receiver(Add V W)));intros J f m P p dst;rewrite result_ren;rewrite room_ren in p,dst.
 pose proof(m _ A)as old;rewrite input_ren in old.
 eapply(finish _ _ _ _ _ _ _ _ _ _ _ _);[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|exact old|exact p|exact dst].
Qed.
Print Assumptions construct.
