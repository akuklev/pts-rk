(** Evaluate arithmetic once per operand and retain the original local bound. *)
From Stdlib Require Import Lists.List. Import ListNotations.
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermGraphs.
From DirectWitness Require Import Machine Observation.
From DirectAdmission Require Import Compact.
From DirectBinary Require Import Formula Language.
Import ArithmeticTermGraphs.ArithmeticTermGraphs.
Definition value v s := E.term_value v (expand s).
Definition fits w v s := Nat.leb (cap v (expand s)) w.
Definition arguments x y := Both (Both x y) Head.
Definition lv := Then Head (Then Head Head).
Definition rv := Then Head (Then Tail Head).
Definition flags := andp (Then Head (Then Head Tail)) (Then Head (Then Tail Tail)).
Definition finish calc := Then (Both calc (Both flags Tail))
 (Both Head (andp (Then Tail Head) (le Head (Then Tail Tail)))).
Definition binary_op calc x y := Then (arguments x y) (finish calc).
Definition counted t := Then (Both t Head) (Both Head (le Head Tail)).
Fixpoint constant n := match n with 0=>Nil | S k=>succ (constant k) end.
Lemma const_ok n x : run (constant n) x=num n.
Proof. induction n; [reflexivity|cbn [run constant succ num]; now rewrite IHn]. Qed.
Definition pair_calc :=
 Then (Both (plus lv rv) lv) (plus (plus (constant 32) (times Head Head)) Tail).
Fixpoint arithmetic t := match t with
 | Var i=>counted (Then Tail (slot i)) | numeral i=>counted(constant i)
 | Add a b=>binary_op (plus lv rv)(arithmetic a)(arithmetic b)
 | Mul a b=>binary_op (times lv rv)(arithmetic a)(arithmetic b)
 | pair_term a b=>binary_op pair_calc (arithmetic a)(arithmetic b)
 | Succ a=>binary_op (succ lv)(arithmetic a)(counted Nil)
 | Exp a=>binary_op (power lv)(arithmetic a)(counted Nil) end.
Definition answer n ok := fork (num n)(num(encode_bool ok)).
Lemma counted_ok t x w n : left x=num w -> run t x=num n ->
 run (counted t) x=answer n (n<=?w).
Proof. intros W T. unfold counted; cbn [run]; rewrite W,T; unfold answer; f_equal; apply le_run; reflexivity. Qed.
Lemma cap_num i v : cap v (T.numeral i)=i.
Proof. induction i; [reflexivity|cbn [T.numeral cap]; rewrite T.numeral_value,IHi; lia]. Qed.
Lemma cap_pair a b v : cap v(T.pair_term a b)=Nat.max(T.pair (E.term_value v a)(E.term_value v b))(Nat.max(cap v a)(cap v b)).
Proof. unfold T.pair_term,T.pair; cbn [cap E.term_value]; rewrite T.numeral_value,cap_num.
 pose proof (value_below_cap a v); pose proof(value_below_cap b v).
 remember (E.term_value v a + E.term_value v b) as n; assert(n<=32+n*n) by nia. lia. Qed.
Lemma max_test a b w : (Nat.max a b <=? w)=(a<=?w)&&(b<=?w).
Proof. apply Bool.eq_true_iff_eq; rewrite andb_true_iff,!Nat.leb_le; lia. Qed.
Lemma bin_ok t x y input w a b f g n :
 left input=num w -> run x input=answer a f -> run y input=answer b g ->
 run t (fork (fork (answer a f)(answer b g)) (num w))=num n ->
 run (binary_op t x y) input=answer n ((f&&g)&&(n<=?w)).
Proof.
 intros W X Y N; unfold binary_op,arguments,finish; cbn [run]; rewrite W,X,Y,N.
 assert (V : run flags (fork (fork (answer a f)(answer b g))(num w))=num(encode_bool(f&&g))) by (apply bool_and; reflexivity). rewrite V.
 unfold answer; cbn [left right]; f_equal; apply bool_and; [reflexivity|apply le_run;reflexivity].
Qed.
Lemma arithmetic_ok t : forall env w v, agrees env v ->
 run (arithmetic t) (fork(num w)env)=answer (value v t)(fits w v t).
Proof.
 induction t; intros env w v E0; unfold value,fits; cbn [arithmetic expand cap E.term_value].
 - apply counted_ok; [reflexivity|apply E0].
 - rewrite T.numeral_value,cap_num. apply counted_ok; [reflexivity|apply const_ok].
 - rewrite max_test. rewrite andb_comm. rewrite <- (andb_true_r (cap v (expand t) <=? w)).
   eapply bin_ok; [reflexivity|apply IHt,E0|apply (counted_ok Nil _ w 0);reflexivity|].
   reflexivity.
 - rewrite !max_test,andb_comm. eapply bin_ok; [reflexivity|apply IHt1,E0|apply IHt2,E0|].
   apply add_run; reflexivity.
 - rewrite !max_test,andb_comm. eapply bin_ok; [reflexivity|apply IHt1,E0|apply IHt2,E0|].
   apply mul_run; reflexivity.
 - rewrite max_test,andb_comm. rewrite <- (andb_true_r (cap v (expand t) <=? w)).
   eapply bin_ok; [reflexivity|apply IHt,E0|apply (counted_ok Nil _ w 0);reflexivity|].
   apply exp_run; reflexivity.
 - rewrite cap_pair,T.pair_value,!max_test,andb_comm.
   eapply bin_ok; [reflexivity|apply IHt1,E0|apply IHt2,E0|].
   unfold pair_calc,T.pair; cbn [run].
   match goal with |- context[run (plus lv rv) ?inp] => rewrite (add_run lv rv inp (value v t1) (value v t2) eq_refl eq_refl) end.
   apply add_run; [apply add_run; [apply const_ok|apply mul_run]; reflexivity|reflexivity].
Qed.
Definition atom_op cmp a b := Then (Both (arithmetic a)(arithmetic b))
 (andp (andp (Then Head Tail)(Then Tail Tail)) (cmp (Then Head Head)(Then Tail Head))).
Definition push_env := Both (Then Tail Head)(Both Head (Then Tail Tail)).
Fixpoint compiler f := match f with
 | eqn a b=>atom_op eqp a b | leq a b=>atom_op le a b | absurd=>Nil
 | both a b=>andp (compiler a)(compiler b)
 | either a b=>inv(andp (inv(compiler a))(inv(compiler b)))
 | all i a=>scan1 (Then Tail(slot i))(Then push_env(compiler a))
 | ex a=>inv(scan1 Head (Then push_env(inv(compiler a)))) end.
Fixpoint truth w v f := match f with
 | eqn a b => (fits w v a && fits w v b) && Nat.eqb(value v a)(value v b)
 | leq a b => (fits w v a && fits w v b) && Nat.leb(value v a)(value v b)
 | absurd=>false | both a b=>truth w v a && truth w v b | either a b=>truth w v a || truth w v b
 | all i a=>scan(fun x=>truth w (E.extend x v) a)(v i)
 | ex a=>negb(scan(fun x=>negb(truth w(E.extend x v)a))w) end.
Lemma truth_spec f : forall w v, truth w v f=true <-> S.realized w v (read f).
Proof. induction f; intros; cbn [truth read S.realized]; unfold fits,value;
 rewrite ?andb_true_iff,?andb_true_iff,?Nat.leb_le,?Nat.eqb_eq,?orb_true_iff,
 ?IHf1,?IHf2,?scan_true,?scan_some; try tauto.
 - split; [discriminate|contradiction].
 - split; intros H x X; apply IHf,H,X.
 - split; intros [x [X H]]; exists x; split; [exact X|apply IHf,H|exact X|apply IHf,H].
Qed.
Lemma executes f : forall env w v, agrees env v ->
 run (compiler f) (fork(num w)env)=num(encode_bool(truth w v f)).
Proof.
 induction f; intros env w v E0; cbn [compiler truth].
 - unfold atom_op; cbn [run]; rewrite !(arithmetic_ok _ _ _ _ E0).
   apply bool_and; [apply bool_and|apply eq_run]; reflexivity.
 - unfold atom_op; cbn [run]; rewrite !(arithmetic_ok _ _ _ _ E0).
   apply bool_and; [apply bool_and|apply le_run]; reflexivity.
 - reflexivity.
 - apply bool_and; auto.
 - rewrite <- Bool.negb_involutive with (b:=(_ || _)%bool),negb_orb.
   apply bool_not,bool_and;apply bool_not; auto.
 - apply inclusive; [apply E0|intro x;apply IHf,pushed,E0].
 - apply bool_not,inclusive; [reflexivity|intro x;apply bool_not,IHf,pushed,E0].
Qed.
Theorem published op p w : run (compiler (query op))(input p w)=
 num(encode_bool(accepts (P.predicate_trace ArithmeticCheckerRules.ArithmeticCheckerRules.program
 (Op.invoke op [E.Var 0])) p w)).
Proof.
 unfold input.
 rewrite (executes _ _ w (E.extend p(fun _=>0))).
 - f_equal; f_equal. apply Bool.eq_true_iff_eq. rewrite truth_spec. symmetry; apply ground.
 - intros [|i]; [reflexivity|]. change (run (slot i) tip=num 0).
   induction i; auto.
Qed.
Print Assumptions executes.
Print Assumptions published.
