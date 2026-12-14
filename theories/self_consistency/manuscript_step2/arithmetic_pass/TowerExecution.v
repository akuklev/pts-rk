(** Consume the tower directly and return the two scoped outputs in the
    caller's original service model. EA selects the ledger and intermediate
    checker models, including the model at the final sampled digit. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticProductComparison ArithmeticExponentLaws ArithmeticSuccessorDeductions ArithmeticFiniteSetActions
 ArithmeticQuantifierBlocks ArithmeticDomainDeductions.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Layers Packets PassInduction
 PassFunding TotalPass TowerSampling TowerFunding.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Ltac pick h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r].
Definition inputs p n s h:=And(table(width p)(service p)(raw p)(history p))
 (And(old(service p)(raw p))(And(old(seed p)(source p))(And(Le(degree p)(seed p))
 (And(Le(seed p)(ceiling p))(And(Le(height p)(ceiling p))(And(Le(Succ s)(height p))
 (And(sc(seed p)(source p)n s)(sc(seed p)(source p)n h)))))))).
Definition result p n s h:=output p(service p)(raw p)n s h.
Lemma inputs_ren p n s h f:rename_formula f(inputs p n s h)=inputs(act(rn f)p)(rn f n)(rn f s)(rn f h).
Proof. unfold inputs,old;cbn [rename_formula];rewrite table_ren,!model_rename,!sc_ren;reflexivity. Qed.
Lemma result_ren p n s h f:rename_formula f(result p n s h)=result(act(rn f)p)(rn f n)(rn f s)(rn f h).
Proof. apply output_ren. Qed.
Lemma deliver G p a y n s h (Y:derives G(old a y))(W:derives G(old(service p)(raw p)))
 (A:derives G(Le a(service p)))(P:derives G(output p a y n s h)):derives G(result p n s h).
Proof.
 eapply(open_packet _ _ _ _ _ _ _ _ _ P);intros J f m x v c row X V C;rewrite result_ren.
 pose proof(m _ Y)as ys;unfold old in ys;rewrite model_rename in ys.
 pose proof(m _ W)as ws;unfold old in ws;rewrite model_rename in ws.
 eapply pack;[exact row|exact(carry _ _ _ _ _ Scope _ ys ws (m _ A) X)|exact(carry _ _ _ _ _ Scope _ ys ws (m _ A) V)|
 exact(transitive _ _ _ _ C (m _ A))].
Qed.
Lemma at_destination G p z start L n s h a y (F:derives G(room p z start))(X:derives G(inputs p n s h))
 (sched:derives G(schedule(with_ledger p z L)))(aM:derives G(Le a(maximum z)))
 (digit:derives G(ArithmeticBoundedDigits.digitF L(Succ(maximum z))(height p)a))
 (Y:derives G(old a y))(B:derives G(Le y(cap(Succ a)))):derives G(result p n s h).
Proof.
 pose(q:=with_ledger p z L).
 assert(bg:derives G(background q)).
 { unfold background;do 6 (apply and_intro;[pick X|]);exact sched. }
 assert(ac:derives G(Le a(ceiling p)))by(eapply transitive;[exact aM|pick F]).
 assert(yc:derives G(Le y(ceiling p))).
 { eapply transitive;[exact B|]. eapply transitive with(t:=cap(Succ(maximum z)));[|pick F].
   apply ArithmeticExponentLaws.monotone,ArithmeticProductComparison.monotone;
   [apply reflexive|apply ArithmeticSuccessorDeductions.successor_monotone,aM]. }
 eapply deliver;[exact Y|pick X|eapply transitive;[exact aM|pick F]|].
 eapply (TotalPass.pass_exists G q (height p) a y n s h bg ac yc).
 unfold input;apply and_intro;[apply reflexive|apply and_intro;[pick X|apply and_intro;[exact digit|]]].
 apply and_intro;[exact Y|apply and_intro;pick X].
Qed.
Lemma sampled G p z start L n s h (F:derives G(room p z start))(X:derives G(inputs p n s h))
 (R:derives G(samples stride z L(height p)))(sched:derives G(schedule(with_ledger p z L))):
 derives G(result p n s h).
Proof.
 eapply(with_sample stride _ _ _ _ _ _ R (reflexive _ _));intros J f m a A D _;rewrite result_ren.
 pose proof(m _ F)as F1;rewrite room_ren in F1.
 pose proof(m _ X)as X1;rewrite inputs_ren in X1.
 pose proof(m _ sched)as s1;rewrite schedule_ren in s1.
 eapply(open_original J a);intros K g m2 y Y B;rewrite result_ren.
 pose proof(m2 _ F1)as F2;rewrite room_ren in F2.
 pose proof(m2 _ X1)as X2;rewrite inputs_ren in X2.
 pose proof(m2 _ s1)as s2;rewrite schedule_ren in s2.
 pose proof(m2 _ D)as D2;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in D2.
 eapply at_destination;[exact F2|exact X2|exact s2|exact(m2 _ A)|exact D2|exact Y|exact B].
Qed.
Theorem run G p z start n s h (F:derives G(room p z start))(X:derives G(inputs p n s h)):
 derives G(result p n s h).
Proof.
 eapply ex_elim;[exact(TowerFunding.construct _ _ _ _ F)|].
 unfold shift_formula;rewrite result_ren.
 match goal with |-derives (?A::_) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G A) end.
 pose proof(m _ F)as F1;rewrite room_ren in F1.
 pose proof(m _ X)as X1;rewrite inputs_ren in X1.
 eapply sampled;[exact F1|exact X1|eapply and_left,and_right,here|eapply and_right,and_right,here].
Qed.
(** Free inputs in order: pass width/table, service width/table, source
    width/table, degree, common ceiling, number of stages, tower window's
    five fields, starting digit, depth, source full code and label code. *)
Definition parameters:=setup(Var 17)(Var 16)(Var 15)(Var 14)(Var 13)(Var 12)
 (Var 11)(Var 10) Zero Zero (Var 9).
Definition tower_parameters:=window(Var 8)(Var 7)(Var 6)(Var 5)(Var 4).
Definition sentence:=ArithmeticQuantifierBlocks.alls 18
 (Imp(room parameters tower_parameters (Var 3))
 (Imp(inputs parameters (Var 2)(Var 1)(Var 0))(result parameters (Var 2)(Var 1)(Var 0)))).
Theorem uniform:derives [] sentence.
Proof. do 18 apply all_intro;do 2 apply imp_intro;eapply run;[apply under,here|apply here]. Qed.
Print Assumptions uniform.
