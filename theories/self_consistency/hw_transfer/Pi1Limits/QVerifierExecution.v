(** Executable checking of an external Hilbert word and a supplied run.
    The code of the word is independent of the interleaving of syntax work.
    Every operand of a proof inference is checked by its recorded address. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix QVerifierCode QVerifierDigits QVerifierPointers.
Import ListNotations.
Unset Implicit Arguments.

Definition ptrb prior f ptr := match nth_error (history prior f) (N.to_nat ptr) with
 | Some atptr=>N.eqb atptr f | None=>false end.
Fixpoint readb prior fs ps := match fs,ps with
 | [],[]=>true | f::ft,p::pt=>ptrb prior f p && readb prior ft pt | _,_=>false end.
Lemma ptrb_spec prior f ptr : ptrb prior f ptr=true <-> hit prior f ptr.
Proof. unfold ptrb,hit;destruct(nth_error _ _) as [v|];[rewrite N.eqb_eq;split;congruence|split;discriminate]. Qed.
Lemma readb_spec prior fs ps : readb prior fs ps=true <-> Forall2(hit prior)fs ps.
Proof.
 revert ps;induction fs as [|f fs IH];intros [|p ps];cbn [readb].
 - split;intros;constructor.
 - split;intro bad;inversion bad.
 - split;intro bad;inversion bad.
 - rewrite andb_true_iff,ptrb_spec,IH;split;[intros [];constructor;assumption|intros H;inversion H;auto].
Qed.
Definition check_entry rules prior e :=
 match nth_error rules (instruction e) with
 | None=>false | Some c=>
 let args:=arguments e in
 (length args =? slots c) && forallb (testb (fun i=>nth i args 0%N))(tests c) &&
 N.eqb (assertion e) (actuals args(head c)) &&
 readb prior (map(actuals args)(premises c))(references e) end.
Lemma entry_spec rules prior e : check_entry rules prior e=true <-> legal_entry rules prior e.
Proof.
 unfold check_entry,legal_entry;destruct(nth_error _ _) as [c|].
 - rewrite !andb_true_iff,Nat.eqb_eq,N.eqb_eq,readb_spec.
   split;[intros [[[arity checks] printed] ptrs];exists c;auto|
    intros [r [same [arity [checks [printed ptrs]]]]];injection same as <-;auto].
 - split;[discriminate|intros [c [H _]];discriminate].
Qed.
Fixpoint monitor rules prior es :=
 match es with []=>Some prior | e::rest=>
 if check_entry rules prior e then monitor rules (assertion e::prior) rest else None end.
Theorem monitor_spec rules prior es out : monitor rules prior es=Some out <-> checked rules prior es out.
Proof.
 revert prior;induction es as [|e es IH];intro prior;cbn [monitor].
 - split;[intros H;injection H as <-;constructor|intros H;inversion H;reflexivity].
 - destruct(check_entry rules prior e) eqn:ok.
   + rewrite IH;split;[apply advance,entry_spec,ok|intro H;inversion H;assumption].
   + split;[discriminate|intro H;inversion H;subst;apply entry_spec in H3;congruence].
Qed.
Definition valid rules word es goal :=
 N.eqb word (conventional es) &&
 match monitor rules [] es with Some (f::_)=>N.eqb f goal | _=>false end.

Theorem ordinary_recoding rules goal :
 (exists p,QVerifierCode.verify rules p goal=true) <->
 exists word es,valid rules word es goal=true.
Proof.
 split.
 - intros [p hp];unfold QVerifierCode.verify in hp.
   destruct(unpack p) as [ls|];[|discriminate];unfold accepted in hp.
   destruct(run rules [] ls) as [[|f rest]|] eqn:used;try discriminate.
   destruct(proj1(recoding _ _ _ _ )used) as [es [_ ok]].
   exists(conventional es),es;unfold valid;rewrite N.eqb_refl,(proj2(monitor_spec _ _ _ _)ok);exact hp.
 - intros [word [es yes]];apply andb_true_iff in yes as [_ yes].
   destruct(monitor rules [] es) as [[|f rest]|] eqn:used;try discriminate.
   apply monitor_spec in used. exists(pack(map erase es));unfold QVerifierCode.verify;rewrite roundtrip.
   assert (done:run rules [] (map erase es)=Some(f::rest)) by (apply recoding;exists es;auto).
   unfold accepted;now rewrite done.
Qed.
Theorem predecessor_simulation word es goal : valid source word es goal=true ->
 exists w' es',valid target w' es' goal=true.
Proof.
 intro ok;apply(proj1(ordinary_recoding target goal)).
 destruct(proj2(ordinary_recoding source goal)(ex_intro _ word (ex_intro _ es ok))) as [p used].
 destruct(proof_code_translation p goal used) as [q [_ [out _]]];exists q;exact out.
Qed.
Example checked_predecessor : exists word es, valid target word es (closed_number(thm q7))=true.
Proof.
 apply(proj1(ordinary_recoding _ _));exists(pack prefix);unfold QVerifierCode.verify;rewrite roundtrip;exact predecessor_proof.
Qed.
Print Assumptions monitor_spec.
Print Assumptions ordinary_recoding.
Print Assumptions predecessor_simulation.
Print Assumptions checked_predecessor.
