From Stdlib Require Import Arith.PeanoNat Lists.List NArith.NArith Bool.Bool Lia.
From Hw Require Import Theories Syntax EAInterpretation HFiniteMarginSemantics
  RelationalInterpretation ArithmeticSemantics.
From CutTransfer Require Ground Transfer.
From FiniteArithmetic Require Quantifiers.
From EqualityPatterns Require FiniteTruth.
From OrderReflection Require FiniteRanks.
Import ListNotations.
Local Open Scope nat_scope.

Inductive matrix :=
| same (i j:nat) | below (i j:nat) | negation (p:matrix) | implies (p q:matrix).

Fixpoint code p := match p with
| same i j => Eq(Var i)(Var j) | below i j => le(Var i)(Var j)
| negation a => Not(code a) | implies a b => Imp(code a)(code b) end.
Definition scope n p := scoped n (code p)=true.
Fixpoint eval (v:nat->nat) p : bool := match p with
| same i j => v i =? v j | below i j => v i <=? v j
| negation a => negb(eval v a) | implies a b => negb(eval v a)||eval v b end.
Definition test n p := forallb(fun xs=>eval (fun i=>nth i xs 0%nat) p)(FiniteRanks.tuples n n).
Definition sentence n p := hfm_prefix n (code p).
Lemma language p : formula_wf TPred (code p)=true.
Proof. induction p;cbn;now rewrite ?IHp,?IHp1,?IHp2. Qed.
Lemma arithmetic_language p : formula_wf TEA (code p)=true.
Proof. induction p;cbn;now rewrite ?IHp,?IHp1,?IHp2. Qed.
Lemma core p : Quantifiers.core (code p).
Proof. induction p;cbn [code];constructor;assumption. Qed.
Lemma syntax n p (sc:scope n p):pi1_pred_sentenceb(sentence n p)=true.
Proof.
 unfold pi1_pred_sentenceb,closed,sentence.
 destruct(hfm_prefix_shape n (code p))as [wf cls]. rewrite wf,cls,Nat.add_0_r,language,sc;cbn.
 clear sc wf cls. induction n as [|n ih].
 - cbn [hfm_prefix]. pose proof(@boundedb_complete _ (Quantifiers.bounded_core _ (core p))) as b.
   remember (code p) as q;clear Heqq;destruct q;cbn [pi1_matrixb];apply orb_true_iff;now left.
 - cbn [hfm_prefix pi1_matrixb];apply orb_true_iff;now right.
Qed.
Lemma standard xs p : eval(fun i=>nth i xs 0%nat)p=true <->
 predicate_arithmetic_denote(Ground.assignment xs)(code p).
Proof.
 induction p as [i j|i j|a ih|a ih b jh].
 - change ((nth i xs 0 =? nth j xs 0%nat)=true <-> N.of_nat(nth i xs 0%nat)=N.of_nat(nth j xs 0%nat)).
   rewrite Nat.eqb_eq;split;[apply f_equal|apply Nat2N.inj].
 - change ((nth i xs 0 <=? nth j xs 0%nat)=true <-> (N.of_nat(nth i xs 0%nat)<=N.of_nat(nth j xs 0%nat))%N).
   rewrite Nat.leb_le;lia.
 - change (negb(eval (fun i=>nth i xs 0%nat) a)=true <-> ~predicate_arithmetic_denote (Ground.assignment xs) (code a)).
   rewrite <-ih;destruct(eval (fun i=>nth i xs 0%nat) a);cbn;intuition discriminate.
 - change ((negb(eval (fun i=>nth i xs 0%nat) a)||eval (fun i=>nth i xs 0%nat) b)=true <->
    (predicate_arithmetic_denote (Ground.assignment xs) (code a)->predicate_arithmetic_denote (Ground.assignment xs) (code b))).
   rewrite <-ih,<-jh;destruct(eval (fun i=>nth i xs 0%nat) a),(eval (fun i=>nth i xs 0%nat) b);cbn;intuition discriminate.
Qed.

Lemma index_values n v (cap:forall i,i<n->v i<=n) :
 In (map v(seq 0 n))(FiniteRanks.tuples n n).
Proof. apply FiniteRanks.issued;split;[now rewrite length_map,length_seq|].
 apply Forall_forall;intros x h;apply in_map_iff in h as [i [<- h]];apply in_seq in h;apply cap;lia. Qed.
Lemma read_index n v i (fit:i<n):nth i(map v(seq 0 n))0=v i.
Proof. transitivity(nth i(map v(seq 0 n))(v 0)).
 - apply nth_indep;rewrite length_map,length_seq;assumption.
 - rewrite map_nth,seq_nth by assumption;reflexivity.
Qed.
Lemma agreement n p (sc:scope n p) (v w:nat->nat) (agree:forall i,i<n -> v i=w i) :
 eval v p=eval w p.
Proof.
 induction p as [i j|i j|a ih|a ih b jh];unfold scope in sc;cbn [code scoped scoped_term] in sc;cbn.
 all:try apply andb_true_iff in sc as [l r].
 all:try solve[apply Nat.ltb_lt in l;apply Nat.ltb_lt in r;now rewrite !agree by assumption].
 - now rewrite ih.
 - now rewrite ih,jh.
Qed.
Lemma at_stage n p m b (sc:scope n p)
 (typed:Transfer.closed_at(Transfer.classifier(sentence n p)m b)):test n p=true.
Proof.
 apply forallb_forall;intros xs member;apply FiniteRanks.issued in member as [len cap].
 destruct(eval (fun i=>nth i xs 0%nat)p)eqn:ans;[reflexivity|exfalso].
 assert(bad:~predicate_arithmetic_denote(Ground.assignment xs)(code p)).
 { rewrite <-(standard xs p),ans;discriminate. }
 apply(Quantifiers.countertuple m xs (code p)(core p) ltac:(now rewrite len) bad).
 unfold Ground.sentence;rewrite len;exact(@FiniteTruth.every_level _ _ _ typed _).
Qed.
Print Assumptions at_stage.
