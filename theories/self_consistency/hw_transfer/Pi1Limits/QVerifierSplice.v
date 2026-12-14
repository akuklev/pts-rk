(** The linear translation uses the actual Hilbert lines of the predecessor
    proof each time Q7 occurs. Earlier-line references are by fact value, so
    inserting lines preserves all earlier lookups. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Lemma execute_weaken rules p q l f : incl p q ->
 execute rules p l=Some f -> execute rules q l=Some f.
Proof.
 intros include;destruct l as [i args];unfold execute.
 destruct(nth_error rules i) as [c|];[|discriminate].
 destruct ((length args =? slots c) && forallb (testb (fun i=>nth i args 0%N)) (tests c)) eqn:first;cbn [andb];[|discriminate].
 destruct(forallb _ (premises c)) eqn:ok;[|discriminate].
 assert (more:forallb (fun a=>existsb (N.eqb (number (fun j=>nth j args 0%N) a)) q)
    (premises c)=true).
 { apply forallb_forall;intros a ha.
   apply (proj1(forallb_forall _ _)ok a) in ha.
   apply existsb_exists in ha as [v [hv eqv]].
   apply existsb_exists;exists v;auto. }
 now rewrite more.
Qed.

Lemma run_append rules old a b : run rules old (a++b)=
 match run rules old a with Some mid=>run rules mid b|None=>None end.
Proof. revert old;induction a as [|l a IH];intro old;[reflexivity|].
 cbn;destruct(execute rules old l);[apply IH|reflexivity]. Qed.

Lemma run_suffix rules xs old out :
 run rules old xs=Some out -> forall more,
 exists out',run rules (old++more) xs=Some out' /\ out'=out++more.
Proof.
 revert old;induction xs as [|l xs IH];intros old H more;cbn in H |- *.
 - inversion H;subst;eauto.
 - destruct(execute rules old l) as [f|] eqn:line;[|discriminate].
   rewrite(execute_weaken rules old (old++more) l f ltac:(intros a ha;apply in_or_app;auto) line).
   apply(IH (f::old) H more).
Qed.

Definition replacement (l:line) :=
 if fst l <? length common then [l] else prefix.
Definition translate := flat_map replacement.

Lemma accepted_last rules prior xs f : accepted rules prior xs f=true ->
 exists rest,run rules prior xs=Some(f::rest).
Proof. unfold accepted;destruct(run rules prior xs) as [[|a rest]|];try discriminate.
 intro eqn;apply N.eqb_eq in eqn;subst;eauto. Qed.

Lemma block src dst l f : incl src dst -> execute source src l=Some f ->
 exists out,run target dst (replacement l)=Some out /\ incl (f::src) out /\
 hd_error out=Some f.
Proof.
 intros include;destruct l as [i args];unfold replacement;cbn [fst].
 destruct (i <? length common) eqn:index.
 - apply Nat.ltb_lt in index.
   assert(same:nth_error source i=nth_error target i).
   { unfold source,target. now rewrite !nth_error_app1 by exact index. }
   intro line. assert (ok:execute target src (i,args)=Some f).
   { unfold execute in line |- *;now rewrite <-same. }
   cbn [run];rewrite(execute_weaken target src dst (i,args) f include ok).
   exists(f::dst);split;[reflexivity|]. split;[intros a [<-|ha];[left|right];auto|reflexivity].
 - apply Nat.ltb_ge in index. unfold execute,source.
   rewrite nth_error_app2 by assumption. destruct (i-length common);[|destruct n;discriminate].
   destruct args as [|a args];[|discriminate].
   intro same;inversion same;subst f;clear same.
   destruct(accepted_last _ _ _ _ predecessor_proof) as [rest start].
   destruct(run_suffix target prefix [] _ start dst) as [out [ok ->]].
   eexists;split;[exact ok|]. split;[|reflexivity].
   intros a [<-|ha];[left;reflexivity|apply in_or_app;right;auto].
Qed.

Theorem run_translation xs src dst out (include:incl src dst) :
 run source src xs=Some out ->
 exists out',run target dst (translate xs)=Some out' /\ incl out out' /\
 (xs<>[] -> hd_error out'=hd_error out).
Proof.
 revert src dst out include;induction xs as [|l xs IH];intros src dst out include ok.
 - cbn [run] in ok;inversion ok;subst. exists dst;split;[reflexivity|]. split;[exact include|contradiction].
 - cbn [run] in ok;destruct (execute source src l) as [f|] eqn:line;[|discriminate].
   destruct(block src dst l f include line) as [mid [start [inc top]]].
   destruct(IH _ _ _ inc ok) as [out' [finish [inc' last]]].
   exists out';split.
   + cbn [translate flat_map];rewrite run_append,start;exact finish.
   + split;[exact inc'|]. intros _. destruct xs as [|l' tail];[|apply last;discriminate].
     cbn in ok,finish;inversion ok;inversion finish;subst;exact top.
Qed.

Theorem proof_translation xs goal : accepted source [] xs goal=true ->
 accepted target [] (translate xs) goal=true.
Proof.
 intro ok;assert(ne:xs<>[]) by (intros ->;discriminate).
 unfold accepted in ok |- *;destruct(run source [] xs) as [[|f rest]|] eqn:result;try discriminate.
 destruct(run_translation xs [] [] _ (incl_refl _) result) as [out [go [_ last]]].
 rewrite go;specialize(last ne);destruct out;inversion last;subst;exact ok.
Qed.
Print Assumptions proof_translation.
