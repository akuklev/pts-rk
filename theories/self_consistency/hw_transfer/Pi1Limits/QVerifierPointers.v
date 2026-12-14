(** Compile the concrete lookup-by-value verifier to a checked execution
    with explicit zero-based addresses. The syntax monitor and Hilbert proof
    have separate chronological address spaces. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat Bool.Bool Lia.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix QVerifierDigits.
Import ListNotations.
Unset Implicit Arguments.

Definition is_assertion f := N.eqb (f mod 16) 14.
Definition history (prior:list N) f :=
 filter (fun a=>Bool.eqb (is_assertion a) (is_assertion f)) (rev prior).
Lemma history_member prior f : In f (history prior f) <-> In f prior.
Proof.
 unfold history;rewrite filter_In,<-in_rev.
 destruct(is_assertion f);cbn;tauto.
Qed.
Fixpoint locate f (xs:list N) : option nat := match xs with
 | []=>None | a::rest=>if N.eqb f a then Some 0 else option_map S (locate f rest) end.
Lemma located f xs : match locate f xs with
 | Some i=>nth_error xs i=Some f | None=>~In f xs end.
Proof.
 induction xs as [|a xs IH];[cbn;tauto|];cbn;destruct(N.eqb_spec f a) as [->|ne];[reflexivity|].
 destruct(locate f xs);cbn;[exact IH|intros [eqn|tail];congruence].
Qed.
Definition hit prior f ptr := nth_error (history prior f) (N.to_nat ptr)=Some f.
Fixpoint addresses prior fs : option(list N) := match fs with
 | []=>Some [] | f::rest=> match locate f (history prior f), addresses prior rest with
   | Some i,Some js=>Some(N.of_nat i::js)|_,_=>None end end.
Lemma address_complete prior fs :
 Forall (fun f=>In f prior) fs -> exists js, addresses prior fs=Some js /\ Forall2 (hit prior) fs js.
Proof.
 intro H;induction H as [|f fs hf ht [js [values hits]]];[exists [];split;constructor|].
 pose proof(located f (history prior f)) as chosen;apply history_member in hf.
 destruct(locate f (history prior f)) as [i|] eqn:ei;[|contradiction].
 exists(N.of_nat i::js);split;[cbn;rewrite ei,values;reflexivity|].
 constructor;[unfold hit;now rewrite Nat2N.id|exact hits].
Qed.
Lemma hit_member prior f i : hit prior f i -> In f prior.
Proof. intro ok;apply history_member;eapply nth_error_In;exact ok. Qed.

Definition actuals (args:list N) := number (fun i=>nth i args 0%N).
Definition legal_entry rules prior e :=
 exists c, nth_error rules (instruction e)=Some c /\
 length(arguments e)=slots c /\
 forallb (testb (fun i=>nth i (arguments e) 0%N)) (tests c)=true /\
 assertion e=actuals (arguments e) (head c) /\
 Forall2 (hit prior) (map (actuals (arguments e)) (premises c)) (references e).
Definition erase e:line := (instruction e,arguments e).
Lemma old_reads prior args ps :
 forallb (fun p=>existsb (N.eqb(actuals args p)) prior) ps=true <->
 Forall (fun f=>In f prior) (map (actuals args) ps).
Proof.
 rewrite forallb_forall,Forall_forall;split.
 - intros h f member;apply in_map_iff in member as [p [<- hp]].
   destruct(proj1(existsb_exists _ _) (h p hp)) as [a [ha eqn]];apply N.eqb_eq in eqn;congruence.
 - intros h p hp;apply existsb_exists;exists(actuals args p);split;[apply h,in_map,hp|apply N.eqb_refl].
Qed.

Theorem compile_entry rules prior l f : execute rules prior l=Some f ->
 exists e,erase e=l /\ assertion e=f /\ legal_entry rules prior e.
Proof.
 destruct l as [i args];unfold execute;destruct(nth_error rules i) as [c|] eqn:atc;[|discriminate].
 change ((if (length args =? slots c) && forallb (testb (fun j=>nth j args 0%N)) (tests c) &&
    forallb (fun p=>existsb (N.eqb(actuals args p)) prior) (premises c)
   then Some(actuals args (head c)) else None)=Some f -> exists e, erase e=(i,args) /\ assertion e=f /\ legal_entry rules prior e).
 destruct (_ && _) eqn:ok;[|discriminate];intro same;injection same as <-.
 repeat rewrite andb_true_iff in ok;destruct ok as [[arity tests_ok] read].
 apply Nat.eqb_eq in arity;apply old_reads in read.
 destruct(address_complete _ _ read) as [ptrs [_ found]].
 exists(Entry (actuals args(head c)) i args ptrs);repeat split;try reflexivity.
 exists c;repeat split;assumption.
Qed.
Theorem erase_entry rules prior e : legal_entry rules prior e ->
 execute rules prior (erase e)=Some(assertion e).
Proof.
 intros [c [slot [arity [checked [printed refs]]]]].
 unfold erase,execute;rewrite slot,arity,Nat.eqb_refl,checked;cbn [andb].
 assert (reads:Forall (fun f=>In f prior) (map (actuals(arguments e))(premises c))).
 { induction refs;constructor;[eapply hit_member;eassumption|assumption]. }
 apply old_reads in reads;change ((if forallb (fun p=>existsb(N.eqb(actuals(arguments e)p))prior)(premises c)
 then Some(actuals(arguments e)(head c)) else None)=Some(assertion e)).
 now rewrite reads,printed.
Qed.

Inductive checked rules : list N -> list entry -> list N -> Prop :=
 | finished prior : checked rules prior [] prior
 | advance prior e es out : legal_entry rules prior e ->
   checked rules (assertion e::prior) es out -> checked rules prior (e::es) out.
Theorem recoding rules ls prior out : run rules prior ls=Some out <->
 exists es,map erase es=ls /\ checked rules prior es out.
Proof.
 split.
 - revert prior;induction ls as [|l ls IH];intros prior;cbn [run].
   + intros eqn;injection eqn as <-;exists [];split;constructor.
   + destruct(execute rules prior l) as [f|] eqn:step;[|discriminate].
     intro rest;destruct(compile_entry _ _ _ _ step) as [e [er [af ok]]].
     destruct(IH _ rest) as [es [ers proof]];exists(e::es);split;[cbn;congruence|].
     apply advance;[exact ok|now rewrite af].
 - intros [es [<- ok]];induction ok;cbn [map run];[reflexivity|now rewrite erase_entry by assumption].
Qed.
Definition proof_rows es := filter (fun e=>is_assertion(assertion e)) es.
Definition conventional es := packed(proof_rows es).

(** The projections used by MP and generalization at the time of a read
    are exactly the earlier proof digits, in their original order. *)
Lemma current_history es f (typed:is_assertion f=true) :
 history (rev(map assertion es)) f = map assertion (proof_rows es).
Proof.
 unfold history,proof_rows;rewrite rev_involutive,typed;induction es as [|e es IH];[reflexivity|].
 cbn;destruct(is_assertion(assertion e));cbn in *;congruence.
Qed.
Example concrete_tags : is_assertion (closed_number contradiction)=true.
Proof. reflexivity. Qed.

Print Assumptions recoding.
Print Assumptions current_history.
