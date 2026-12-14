(** A deterministic two-sided propositional sequent calculus over Hw formulas.
    A signed formula records its assumed truth value on an open branch.
    Quantified subformulas, if present, are opaque atoms. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Import Syntax BinaryCodec.
From Pi1Limits Require RankExpansion.
Import ListNotations.
Unset Implicit Arguments.

Definition signed := (bool * formula)%type.
Record state := State { positive : list formula; negative : list formula; pending : list signed }.
Inductive view := Done | One (s:state) | Both (l r:state).

Definition next s :=
 let '(State p n work):=s in
 match work with
 | [] => Done
 | (sign,a)::rest =>
   let push xs:=State p n (xs++rest) in
   match a with
   | Not b => One (push [(negb sign,b)])
   | Imp b c => if sign then Both (push [(false,b)]) (push [(true,c)])
                else One (push [(true,b);(false,c)])
   | _ => One (if sign then State (a::p) n rest else State p (a::n) rest)
   end
 end.

Fixpoint nodes a := match a with Not b=>S(nodes b) | Imp b c=>S(nodes b+nodes c) | _=>1 end.
Definition work s := fold_right (fun v total=>nodes(snd v)+total) 0 (pending s).
Lemma decreases s :
 match next s with Done=>True | One t=>work t<work s | Both l r=>work l<work s /\ work r<work s end.
Proof.
 destruct s as [p n [|[sign a] rest]];[exact I|].
 destruct a,sign;cbn [next work nodes pending app fold_right snd];lia.
Qed.

Definition member a xs:=existsb (formula_eqb a) xs.
Lemma member_spec a xs : member a xs=true <-> In a xs.
Proof.
 unfold member;rewrite existsb_exists. split.
 - intros [b [inside test]];apply formula_eqb_eq in test;now subst.
 - intro inside;exists a;split;[exact inside|apply formula_eqb_refl].
Qed.
Definition clash s:=existsb (fun a=>member a (negative s)) (positive s).
Definition eval_atom := formula -> bool.
Fixpoint eval (v:eval_atom) a := match a with
 | Not b=>negb(eval v b) | Imp b c=>implb(eval v b)(eval v c) | _=>v a end.
Definition holds (v:eval_atom) s :=
 (forall a, In a (positive s) -> v a=true) /\
 (forall a, In a (negative s) -> v a=false) /\
 Forall (fun sf=>eval v(snd sf)=fst sf) (pending s).
Definition valid s:=forall v, ~holds v s.

Lemma clash_spec p n : clash(State p n [])=true <-> valid(State p n []).
Proof.
 unfold clash,valid,holds;cbn [positive negative pending];rewrite existsb_exists.
 split.
 - intros [a [yes test]] v [hp [hn _]].
   specialize(hp a yes);specialize(hn a (proj1(member_spec a n)test));congruence.
 - intro closed. destruct(existsb (fun a=>member a n) p) eqn:E.
   + now apply existsb_exists in E.
   + exfalso;apply (closed(fun a=>member a p)). split.
     * intros a hp;now apply member_spec.
     * split;[|constructor]. intros a hn. destruct(member a p) eqn:ap;[|reflexivity].
       assert(existsb (fun a=>member a n)p=true).
       { apply existsb_exists;exists a;split;[now apply member_spec|now apply member_spec]. }
       congruence.
Qed.

Lemma local_semantics v s :
 holds v s <->
 match next s with Done=>holds v s | One t=>holds v t | Both l r=> holds v l \/ holds v r end.
Proof.
 destruct s as [p n [|[sign a] rest]];[reflexivity|].
 assert (cons_test:forall (atoms:list formula) a (b:bool),
   (forall f, In f (a::atoms) -> v f=b) <-> v a=b /\ (forall f, In f atoms -> v f=b)).
 { intros;split.
   - intros all;split;[apply all;left;reflexivity|intros;apply all;now right].
   - intros [head tail] f [<-|inside];auto. }
 destruct a,sign;unfold holds;cbn [next pending positive negative app];
 repeat rewrite Forall_cons_iff;cbn [fst snd eval negb];
 rewrite ?cons_test;
 try (destruct (eval v a1),(eval v a2));try (destruct (eval v a));
 cbn [negb implb];intuition congruence.
Qed.

(** Each node is decoded in the current sequent. Unary nodes carry a zero
    tag; binary nodes carry both subtrees. The empty branch must close. *)
Fixpoint verify (tree:code_tree) s :=
 match next s with
 | Done=>match tree with Atom 0=>clash s | _=>false end
 | One t=>match tree with Fork (Atom 0) child=>verify child t | _=>false end
 | Both l r=>match tree with Fork a b=>verify a l && verify b r | _=>false end
 end.

Fixpoint build fuel s :=
 match fuel,next s with
 | S f, One t=>Fork (Atom 0) (build f t)
 | S f, Both l r=>Fork (build f l) (build f r)
 | _,_=>Atom 0 end.

Lemma closed s : next s=Done -> clash s=true <-> valid s.
Proof. destruct s as [p n [|[b a] rest]];[intros;apply clash_spec|].
 destruct a,b;discriminate. Qed.

Theorem complete fuel : forall s,work s<=fuel -> valid s -> verify(build fuel s)s=true.
Proof.
 induction fuel as [|f ih];intros s room sound;pose proof(decreases s) as dec;
 destruct(next s) as [|t|l r] eqn:step;rewrite step in dec || idtac;
 try solve [lia];cbn [build];rewrite ?step;cbn [verify];rewrite ?step.
 - apply(proj2(closed s step));exact sound.
 - apply(proj2(closed s step));exact sound.
 - apply ih;[lia|]. intros v sat;apply(sound v),(proj2(local_semantics v s));now rewrite step.
 - assert(leftvalid:valid l /\ valid r).
   { split;intros v sat;apply(sound v),(proj2(local_semantics v s));rewrite step;auto. }
   destruct leftvalid as [vl vr];apply andb_true_iff;split;apply ih;auto;lia.
Qed.

Lemma bit_budget fuel : forall s, RankExpansion.bits(build fuel s)+1 <= 3*2^(S fuel).
Proof.
 induction fuel as [|f ih];intro s;cbn [build];destruct(next s) as [|t|l r];
 try change (RankExpansion.bits(Atom 0)) with 2;try rewrite RankExpansion.fork_bits;
 try change (RankExpansion.bits(Atom 0)) with 2;cbn [Nat.pow];try lia.
 all: try specialize(ih t);try pose proof(ih l);try pose proof(ih r); cbn [Nat.pow] in *;try lia.
 pose proof(pow2_ge_succ f);lia.
Qed.
Print Assumptions complete.
Print Assumptions bit_budget.
