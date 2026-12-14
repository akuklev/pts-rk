(** Finite separating algebras for the literal eleven-clause evaluator.
    For a selected computation, remember just the calls it makes. An
    arbitrary proposed row must agree on every remembered program/input. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From DirectWitness Require Import Machine Graph.
From DirectBinary Require Import Dictionary.
Import ListNotations.
Definition children r xs := map (fun p=>fill p xs) (earlier(schema r)).
Definition parent r xs := fill(conclusion(schema r))xs.
Definition input j := left(right j).
Definition output j := right(right j).
Definition same a b := left a=left b /\ input a=input b.
Definition respects (table:list tree) j :=
 forall old, In old table -> same j old -> output j=output old.
Lemma local_determinacy r s xs ys :
 (forall a b, In a (children r xs) -> In b (children s ys) ->
              same a b -> output a=output b) ->
 same (parent r xs) (parent s ys) ->
 output(parent r xs)=output(parent s ys).
Proof.
 intros H [prog data]. destruct r,s;
 cbn [children parent schema conclusion earlier map fill goal binary instr leaf zero num v left right input output] in *;
 try congruence.
 all: repeat match type of H with
 | forall a b, In a (?x :: ?xs) -> In b (?y :: ?ys) -> _ =>
   let F:=fresh in pose proof (H x y (or_introl eq_refl) (or_introl eq_refl)) as F;
   unfold same,input,output in F;cbn [left right] in F;
   specialize (F ltac:(split;congruence));
   try match xs with ?x' :: _ => match ys with ?y' :: _ =>
     let S:=fresh in pose proof (H x' y' (or_intror(or_introl eq_refl)) (or_intror(or_introl eq_refl))) as S;
     unfold same,input,output in S;cbn [left right] in S;
     specialize (S ltac:(split;congruence)) end end;
   clear H
 end;congruence.
Qed.
Record step := Step { op:opcode; data:list tree }.
Definition head s := parent (op s)(data s).
Definition tail s := children (op s)(data s).
Definition closed (log:list step) := forall s, In s log ->
 forall j, In j (tail s) -> In j (map head log).
Lemma algebra log (complete:closed log) r xs :
 Forall (respects(map head log)) (children r xs) -> respects(map head log)(parent r xs).
Proof.
 intros earlier j found match_key. apply in_map_iff in found as [s [<- inside]].
 apply (local_determinacy r (op s) xs (data s));[|exact match_key].
 intros a b A B same_key. apply Forall_forall with (x:=a) in earlier;[|exact A].
 apply earlier;[exact (complete s inside b B)|exact same_key].
Qed.
Definition book j := {log:list step | closed log /\ In j (map head log)}.
Fixpoint collect xs ps (hs:proofs book xs ps) : list step :=
 match ps return proofs book xs ps -> list step with
 | []=>fun _=>[] | p::qs=>fun h=>proj1_sig(fst h)++collect xs qs (snd h)
 end hs.
Lemma collect_closed xs ps (hs:proofs book xs ps) : closed(collect xs ps hs).
Proof.
 induction ps as [|p ps IH];[intros s bad;contradiction|].
 destruct hs as [[l [L J]] rest]. cbn [collect fst snd proj1_sig].
 intros s inside j child. rewrite map_app,in_app_iff;apply in_app_iff in inside as [s1|s2].
 - left;apply (L s s1 j child).
 - right;exact (IH rest s s2 j child).
Qed.
Lemma collect_has xs ps (hs:proofs book xs ps) :
 forall j,In j (map (fun p=>fill p xs) ps) -> In j (map head(collect xs ps hs)).
Proof.
 induction ps as [|p ps IH];[intros j bad;contradiction|].
 destruct hs as [[l [L J]] rest]. cbn [collect fst snd proj1_sig map].
 intros j [<-|inside];rewrite map_app,in_app_iff;[left;exact J|right;apply IH;exact inside].
Qed.
Definition insert r xs (_:length xs=arity(schema r)) (hs:proofs book xs(earlier(schema r))) : book(parent r xs).
Proof.
 exists (Step r xs :: collect xs _ hs);split;[|now left].
 intros s [<-|previous] j child;right.
 - apply collect_has;exact child.
 - eapply collect_closed;eassumption.
Defined.
Definition execution := evaluate book insert.
Definition finite_test log j :=
 forallb (fun old=> negb(equal(left j)(left old) && equal(input j)(input old)) ||
                     equal(output j)(output old)) (map head log).
Lemma equality a b : equal a b=true <-> a=b.
Proof. split;[apply equal_true|intros ->;induction b;cbn;auto;now rewrite IHb1,IHb2]. Qed.
Lemma test_spec log j : finite_test log j=true <-> respects(map head log)j.
Proof.
 unfold finite_test,respects,same;rewrite forallb_forall;split;intros H old inside.
 - specialize (H old inside). intros [A B]. rewrite A,B, (proj2 (equality _ _) eq_refl),
    (proj2 (equality _ _) eq_refl) in H. now apply equality.
 - destruct (equal(left j)(left old)) eqn:A,(equal(input j)(input old)) eqn:B;cbn;auto.
   apply equality,H;auto. split;now apply equality.
Qed.
Lemma tests_to_rows log xs ps :
 proofs (fun j=>finite_test log j=true) xs ps ->
 Forall (respects(map head log)) (map (fun p=>fill p xs) ps).
Proof.
 induction ps;intros h;constructor.
 - apply test_spec;exact(fst h).
 - exact (IHps(snd h)).
Qed.
Theorem separates p x :
 {log:list step |
  (forall r xs, Forall (fun j=>finite_test log j=true) (children r xs) ->
                finite_test log (parent r xs)=true) /\
  forall y, finite_test log (claim p x y)=true <-> y=run p x}.
Proof.
 destruct (execution p x) as [log [C J]]. exists log;split.
 - intros r xs H;apply test_spec,algebra;[exact C|].
   eapply Forall_impl;[|exact H];intros a h;now apply test_spec.
 - intro y;split.
   + intro h;apply test_spec in h. apply (h _ J). split;reflexivity.
   + intros ->. apply (evaluate (fun j=>finite_test log j=true)).
     intros r xs l children_ok. apply test_spec,algebra;[exact C|].
     exact (tests_to_rows _ _ _ children_ok).
Defined.
Print Assumptions local_determinacy.
Print Assumptions algebra.
Print Assumptions separates.
