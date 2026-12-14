(** Traversal cost of finite truth: run evaluates both branches and every
    element of a quantifier. Count syntax visits, hull iterations, and up to
    i+1 digit operations for a variable i. Arithmetic is charged per call. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Syntax.
From ModelData Require Table.
From AppendixA Require FiniteCodes.
From Pi1Limits Require FiniteCostEval.
Module H:=Hw.Syntax.
Module E:=FiniteCostEval.

Fixpoint term_work k t :=
 match t with
 | H.Var i => S i
 | H.Fn1 0 a => S (S k + term_work k a)
 | _ => 1 end.
Fixpoint visits k D p :=
 match p with
 | H.Eq a b | H.Rel2 0 a b => S(term_work k a + term_work k b)
 | H.Imp a b => S(visits k D a + visits k D b)
 | H.Not a => S(visits k D a)
 | H.All a => S(D * visits k D a)
 | _ => 1 end.

Definition all_rows (f:nat->bool*nat) xs :=
 fold_right (fun x (acc:bool*nat) =>
   let '(bit,work):=f x in (bit && fst acc,work+snd acc)) (true,0) xs.
Lemma all_rows_exact f xs n (uniform:forall i,snd(f i)=n):
 all_rows f xs=(forallb(fun x=>fst(f x))xs,length xs*n).
Proof.
 induction xs as [|i rest ih];[reflexivity|]. change
 ((let '(b,w):=f i in (b && fst(all_rows f rest), w+snd(all_rows f rest)))=(fst(f i) && forallb(fun x=>fst(f x))rest,n+length rest*n)).
 rewrite ih;specialize(uniform i);destruct(f i);cbn in *;congruence.
Qed.

Fixpoint run k env p : bool*nat :=
 match p with
 | H.Eq a b => (E.term k env a =? E.term k env b,S(term_work k a+term_work k b))
 | H.Rel2 0 a b => (Nat.testbit(E.term k env b)(E.term k env a),S(term_work k a+term_work k b))
 | H.Imp a b => let '(u,i):=run k env a in let '(v,j):=run k env b in (implb u v,S(i+j))
 | H.Not a => let '(b,i):=run k env a in (negb b,S i)
 | H.All a => let '(b,i):=all_rows(fun x=>run k(E.push x env)a)(seq 0(Table.size k)) in (b,S i)
 | _ => (false,1) end.

Theorem run_exact k p : forall env,run k env p=(E.eval k env p,visits k(Table.size k)p).
Proof.
 induction p;intro env;cbn [run E.eval visits];try reflexivity.
 - destruct n;reflexivity.
 - now rewrite IHp1,IHp2.
 - now rewrite IHp.
 - rewrite(all_rows_exact _ _ (visits k(Table.size k)p)) by (intro i;now rewrite IHp).
   rewrite length_seq. f_equal. induction (seq 0 (Table.size k)) as [|i rest tail];[reflexivity|].
   cbn [forallb];rewrite IHp,tail;reflexivity.
Qed.

Fixpoint depth p :=
 match p with
 | H.Imp a b=>Nat.max(depth a)(depth b)
 | H.Not a=>depth a | H.All a=>S(depth a) | _=>0 end.
Fixpoint weight k p :=
 match p with
 | H.Eq a b | H.Rel2 0 a b=>S(term_work k a+term_work k b)
 | H.Imp a b=>S(weight k a+weight k b)
 | H.Not a | H.All a=>S(weight k a) | _=>1 end.

Lemma polynomial k D p : visits k D p<=weight k p*(S D)^depth p.
Proof.
 induction p;cbn [visits weight depth];try (rewrite Nat.pow_0_r,Nat.mul_1_r;lia).
 - set(m:=Nat.max(depth p1)(depth p2)).
   assert(L:(S D)^depth p1<=(S D)^m)by(apply Nat.pow_le_mono_r;unfold m;lia).
   assert(R:(S D)^depth p2<=(S D)^m)by(apply Nat.pow_le_mono_r;unfold m;lia).
   pose proof(Nat.pow_nonzero (S D)m ltac:(lia));nia.
 - pose proof(Nat.pow_nonzero (S D)(depth p) ltac:(lia));nia.
 - rewrite Nat.pow_succ_r'. pose proof(Nat.pow_nonzero (S D)(depth p) ltac:(lia));nia.
Qed.

Lemma term_linear k t : term_work k t <= S k * term_work 0 t.
Proof. induction t;cbn [term_work];try nia. destruct n;cbn;nia. Qed.
Lemma weight_linear k p : weight k p <= S k * weight 0 p.
Proof.
 induction p;cbn [weight];try nia.
 - pose proof(term_linear k t);pose proof(term_linear k t0);nia.
 - destruct n;cbn [weight];try nia. pose proof(term_linear k t);pose proof(term_linear k t0);nia.
Qed.
Theorem work_bound k env p :
 snd(run k env p)<= (S k * weight 0 p) * (S(Table.size k))^depth p.
Proof.
 rewrite run_exact;cbn [snd]. eapply Nat.le_trans;[apply polynomial|].
 now apply Nat.mul_le_mono_r,weight_linear.
Qed.
Print Assumptions run_exact.
Print Assumptions work_bound.
