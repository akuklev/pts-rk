(** Allocate also the receiving raw and six-rule tables. Both actual
    tables and the certificate stay available in a bounded output formula. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticLeastModelSubstitution
 ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticSourceModelWitnesses ArithmeticDomainSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptSignedShift Require Export Allocated.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation cap t:=(ArithmeticFiniteSetActions.capacity(Succ t)).
Definition start V H W R b n e s t k s' t':=And(model W R(Succ W))(And(TypingProgram.model V R(Succ W)H)
 (And(Le k n)(And(raw V H(op(kind_of b))[n;e;s;t])(And(graph W R k s s')(graph W R k t t'))))).
Definition end_state U P L b n e s t:=And(model U P(Succ U))(And(TypingProgram.model U P(Succ U)L)(written U L b n e s t)).
Definition result z b n e s t:=locals 2(storage z)(end_state(Var 2)(Var 0)(Var 1)b(Var 3)(Var 4)(Var 5)(Var 6))
 [receiver z;n;e;s;t](fun _=>Zero).
Lemma start_ren V H W R b n e s t k x y f:rename_formula f(start V H W R b n e s t k x y)=
 start(rn f V)(rn f H)(rn f W)(rn f R)b(rn f n)(rn f e)(rn f s)(rn f t)(rn f k)(rn f x)(rn f y).
Proof. unfold start,graph,raw;cbn[rename_formula];rewrite model_rename,TypingViews.model_ren,!fact_rename;reflexivity. Qed.
Lemma written_sub V H b n e s t f:subst_formula f(written V H b n e s t)=written(st f V)(st f H)b(st f n)(st f e)(st f s)(st f t).
Proof. unfold written,BEx,raw;cbn [subst_formula];rewrite fact_subst;cbn [map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma end_sub U P L b n e s t f:subst_formula f(end_state U P L b n e s t)=end_state(st f U)(st f P)(st f L)b(st f n)(st f e)(st f s)(st f t).
Proof. unfold end_state,model,TypingProgram.model;cbn [subst_formula];rewrite written_sub,!ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.original_operator_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma room_ren z f:rn f(receiver z)=receiver(rn f z).
Proof. unfold receiver,shifts,middle;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma result_ren z b n e s t f:rename_formula f(result z b n e s t)=result(rn f z)b(rn f n)(rn f e)(rn f s)(rn f t).
Proof. unfold result;rewrite locals_ren;cbn [map];unfold storage;rewrite ArithmeticTermTowerBounds.iterate_rename,room_ren;reflexivity. Qed.
Lemma pack G z P L b n e s t (p:derives G(Le P(cap(receiver z))))(l:derives G(Le L(cap(receiver z))))
 (D:derives G(end_state(receiver z)P L b n e s t)):derives G(result z b n e s t).
Proof. eapply(introduce _ _ _ _ _ _ (fun i=>nth i[P;L]Zero));[intros [|[|i]] lt;first[eapply transitive;[exact p|apply table_room,reflexive]|
 eapply transitive;[exact l|apply table_room,reflexive]|lia]|]. unfold RoundLogic.call;rewrite end_sub;exact D. Qed.
Local Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in take r].
Lemma finish G z V H W R P b n e s t k x y(v:derives G(Le V z))(w:derives G(Le W z))
 (A:derives G(start V H W R b n e s t k x y))(p:derives G(Le P(cap(receiver z))))
 (dst:derives G(model(receiver z)P(Succ(receiver z)))):derives G(result z b n e x y).
Proof.
 eapply ex_elim;[exact(TypingProgram.build G(receiver z)P(Succ(receiver z)))|].
 match goal with |-derives (?F::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);
 pose proof(here J F)as one end. unfold shift_formula;rewrite result_ren.
 pose proof(m _ A)as old;rewrite start_ren in old. pose proof(m _ dst)as dt;rewrite model_rename in dt;cbn[rename_term]in dt;rewrite room_ren in dt.
 pose proof(m _ p)as pp;cbn[rename_formula rename_term]in pp;match type of pp with derives ?J _=>change(derives J (Le(rn S P)(cap(rn S(receiver z)))))in pp end;rewrite room_ren in pp.
 match type of one with derives ?J _=>change(derives J (And(Le(Var 0)(cap(rn S(receiver z))))(TypingProgram.model(rn S(receiver z))(rn S P)(Succ(rn S(receiver z)))(Var 0))))in one end;rewrite room_ren in one.
 apply(pack _ _ (rn S P)(Var 0));[exact pp|exact(and_left _ _ _ one)|].
 apply and_intro;[exact dt|apply and_intro;[exact(and_right _ _ _ one)|]].
 eapply(at_receiver _ (rn S V)(rn S H)(rn S W)(rn S R)(rn S z) _ _ _ _ _ _ _ (rn S s)(rn S t)(rn S k));
 [exact(m _ v)|exact(m _ w)|apply reflexive|apply reflexive|take old|take old|exact dt|take one|take old|take old|take old|take old].
Qed.
Theorem construct G V H W R b n e s t k x y(raw0:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (kn:derives G(Le k n))(row:derives G(raw V H(op(kind_of b))[n;e;s;t]))(sx:derives G(graph W R k s x))(ty:derives G(graph W R k t y)):
 derives G(result(Add V W)b n e x y).
Proof.
 assert(A:derives G(start V H W R b n e s t k x y))by(repeat first[assumption|apply and_intro]).
 eapply(raw_table G(receiver(Add V W)));intros J f m P p dst;rewrite result_ren;rewrite room_ren in p,dst.
 pose proof(m _ A)as old;rewrite start_ren in old.
 eapply(finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ _);[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|exact old|exact p|exact dst].
Qed.
Print Assumptions construct.
