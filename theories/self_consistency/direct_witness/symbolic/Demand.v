(** A single fixed loop strips one right child per unit of fuel. Its output
    root can depend on an input constructor beyond every fixed list of
    inspected paths. The actual fuel gives an exact input path. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From DirectWitness Require Import Graph Machine.
From DirectPremise Require Import Execution.
From DirectSymbolic Require Import Subtree Agreement.
Import ListNotations.
Definition strip := Loop Id (Then Machine.prev Tail).
Lemma missing p : pick p tip=tip. Proof. destruct p;reflexivity. Qed.
Lemma append_path p : forall q t, pick(p++q)t=pick q(pick p t).
Proof. induction p as [|b p IH];intros q [|l r];cbn;auto using eq_sym,missing. Qed.
Lemma one p t : pick(true::p)t=pick p(right t).
Proof. destruct t;cbn;auto using eq_sym,missing. Qed.
Definition required fuel p := repeat true(count fuel)++p.
Theorem route fuel t p :
 pick p(run strip (fork fuel t))=pick(required fuel p)t.
Proof.
 change(pick p(iterate t (fun _ a=>right a) fuel)=pick(required fuel p)t).
 revert p;induction fuel as [|a _ b IH];intro p;[reflexivity|].
 cbn [iterate];rewrite <-one,IH. unfold required;cbn [count repeat].
 f_equal. generalize (count b);intro k;induction k as [|k H];[reflexivity|cbn [repeat List.app];f_equal;exact H].
Qed.
Definition agrees ps x y := forall p, In p ps -> Agreement.bit(pick p x)=Agreement.bit(pick p y).
Definition depth (ps:list(list bool)) := fold_right Nat.max 0 (map (@length bool) ps).
Lemma covered ps p : In p ps -> length p<=depth ps.
Proof. induction ps as [|q ps IH];[contradiction|]. intros [<-|H];[apply Nat.le_max_l|eapply Nat.le_trans;[exact(IH H)|apply Nat.le_max_r]]. Qed.
Fixpoint hide n t := match n with 0=>t|S i=>fork tip(hide i t) end.
Lemma hidden p : forall n a b,length p<n -> Agreement.bit(pick p(hide n a))=Agreement.bit(pick p(hide n b)).
Proof. induction p as [|c p IH];intros [|n] a b len;try lia;try reflexivity.
 destruct c;cbn;[apply IH;cbn in len;lia|reflexivity]. Qed.
Lemma unhide n t : pick(repeat true n)(hide n t)=t.
Proof. induction n;[reflexivity|exact IHn]. Qed.
Theorem misses ps :
 {fuel:tree & {l:tree & {r:tree | agrees ps l r /\
 run strip (fork fuel l)=tip /\ run strip(fork fuel r)=num 1}}}.
Proof.
 set(k:=S(depth ps));exists(num k),(hide k tip),(hide k(num 1)).
 split;[intros p I;apply hidden;unfold k;pose proof(covered ps p I);lia|].
 split; [change(pick [](run strip(fork(num k)(hide k tip)))=tip)
        |change(pick [](run strip(fork(num k)(hide k(num 1))))=num 1)];rewrite route;unfold required;
 rewrite count_num,app_nil_r,unhide;reflexivity.
Defined.
Definition runs ps :
 {f:tree & {l:tree & {r:tree & (agrees ps l r *
  (Execution.evidence(History.at_row(Run.quote(claim strip(fork f l)tip))) *
   Execution.evidence(History.at_row(Run.quote(claim strip(fork f r)(num 1))))))%type}}}.
Proof.
 destruct(misses ps) as [f [l [r [same [a b]]]]]. exists f,l,r;split;[exact same|].
 split;[rewrite <-a|rewrite <-b];apply Execution.full.
Defined.
Print Assumptions route.
Print Assumptions misses.
Print Assumptions runs.
