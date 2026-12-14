(** A stand-alone two-pass verifier. First certify only term/formula,
    shift and substitution facts. Then check only Hilbert assertions, in
    the order in the radix word. Both passes retain their original pointers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix QVerifierCode QVerifierDigits
 QVerifierPointers QVerifierExecution QVerifierTape QVerifierPackedRun.
Import ListNotations.
Unset Implicit Arguments.

Definition bucket b := filter (fun f=>Bool.eqb (is_assertion f) b).
Lemma buckets b d xs : bucket b (bucket d xs)=if Bool.eqb b d then bucket b xs else [].
Proof.
 induction xs as [|a xs IH];[destruct b,d;reflexivity|].
 destruct b,d;unfold bucket in *;cbn [filter];destruct(is_assertion a)eqn:kind;
 cbn [Bool.eqb filter] in *;rewrite ?kind;cbn [Bool.eqb];now rewrite IH.
Qed.
Lemma history_index prior f : history prior f=rev(bucket(is_assertion f)prior).
Proof. apply filter_rev. Qed.

Definition labelled p := match p with tagged i _=>i<?16|_=>false end.
Definition routed c:=labelled(head c) && forallb labelled(premises c) &&
 (negb(existsb proof_fact(premises c))||proof_fact(head c)).
Lemma routing qp:forallb routed (program qp)=true.
Proof. destruct qp;vm_compute;reflexivity. Qed.
Lemma tag_result env p (lab:labelled p=true):is_assertion(number env p)=proof_fact p.
Proof.
 destruct p as [i|i|p|p q|i p];try discriminate;cbn [labelled] in lab;apply Nat.ltb_lt in lab.
 unfold is_assertion;cbn [number];replace (16*number env p+N.of_nat i)%N
 with (N.of_nat i+number env p*16)%N by nia.
 rewrite N.Div0.mod_add,N.mod_small by lia.
 do 16 (destruct i;[reflexivity|]);lia.
Qed.
Lemma syntax_needs qp e c (ref:nth_error(program qp)(instruction e)=Some c)
 (art:assertion e=actuals(arguments e)(head c)) (is_syntax:is_assertion(assertion e)=false):
 forall f,In f (map(actuals(arguments e))(premises c)) -> is_assertion f=false.
Proof.
 pose proof(routing qp) as all;apply forallb_forall with (x:=c) in all;[|eapply nth_error_In;exact ref].
 unfold routed in all;repeat rewrite andb_true_iff in all;destruct all as [[head_ok sub_ok] well].
 rewrite art in is_syntax;unfold actuals in is_syntax;rewrite tag_result in is_syntax by exact head_ok.
 rewrite is_syntax,orb_false_r,negb_true_iff in well.
 intros f member;apply in_map_iff in member as [p [<- hp]];unfold actuals.
 rewrite tag_result by (exact(proj1(forallb_forall _ _)sub_ok _ hp)).
 destruct(proof_fact p)eqn:yes;[|reflexivity].
 assert(existsb proof_fact(premises c)=true) by (apply existsb_exists;exists p;auto);congruence.
Qed.
Lemma advance_refs prior new fs js (extension:forall f,In f fs ->
 exists tail,history new f=history prior f++tail):
 Forall2(hit prior)fs js -> Forall2(hit new)fs js.
Proof.
 intro H;induction H;constructor.
 - destruct(extension x (in_eq _ _)) as [tail same];unfold hit in *;rewrite same,nth_error_app1;
   [assumption|apply nth_error_Some;congruence].
 - apply IHForall2;intros f inf;apply extension,in_cons,inf.
Qed.
Lemma ends_with rules prior es out (ok:checked rules prior es out):exists tail,out=tail++prior.
Proof.
 induction ok as [prior|prior e es out step rest [tail same]].
 - exists [];reflexivity.
 - exists(tail++[assertion e]);rewrite <-app_assoc;exact same.
Qed.
Lemma syntax_pass qp prior es out (ok:checked(program qp) prior es out):
 checked (program qp) (bucket false prior) (syntax_rows es) (bucket false out).
Proof.
 induction ok as [prior|prior e es out step rest IH];[constructor|].
 unfold syntax_rows in *;cbn [filter];destruct(is_assertion(assertion e))eqn:syn;cbn [negb].
 - change (checked (program qp)(if Bool.eqb (is_assertion(assertion e)) false then assertion e::bucket false prior
      else bucket false prior) (syntax_rows es) (bucket false out)) in IH;now rewrite syn in IH.
 - apply advance.
   + destruct step as [c [ref [size [tests [art hits]]]]];exists c;repeat split;try assumption.
     eapply advance_refs;[|exact hits];intros f member.
     pose proof(syntax_needs qp e c ref art syn f member) as kind.
     exists [];rewrite app_nil_r,!history_index,kind,buckets;reflexivity.
   + change (checked (program qp)(if Bool.eqb (is_assertion(assertion e)) false then assertion e::bucket false prior
      else bucket false prior) (syntax_rows es) (bucket false out)) in IH;now rewrite syn in IH.
Qed.
Lemma proof_pass qp prior es out (ok:checked(program qp)prior es out):
 checked (program qp) (bucket true prior++bucket false out) (proof_rows es)
  (bucket true out++bucket false out).
Proof.
 induction ok as [prior|prior e es out step rest IH];[constructor|].
 unfold proof_rows in *;cbn [filter];destruct(is_assertion(assertion e))eqn:kind.
 - apply advance.
   + destruct step as [c [ref [size [tests [art hits]]]]];exists c;repeat split;try assumption.
     eapply advance_refs;[|exact hits];intros f member;rewrite !history_index.
     unfold bucket at 1;rewrite filter_app;fold (bucket(is_assertion f)).
     rewrite !buckets;destruct(is_assertion f);cbn [Bool.eqb].
     * exists [];now rewrite !app_nil_r.
     * destruct(ends_with _ _ _ _ rest) as [tail same];rewrite same.
       unfold bucket;rewrite filter_app,rev_app_distr;cbn [app filter];rewrite kind;cbn [Bool.eqb];rewrite rev_app_distr,app_nil_r;eauto.
   + change (checked (program qp)((if Bool.eqb (is_assertion(assertion e)) true
     then assertion e::bucket true prior else bucket true prior)++bucket false out)
     (proof_rows es)(bucket true out++bucket false out)) in IH;now rewrite kind in IH.
 - change (checked (program qp)((if Bool.eqb (is_assertion(assertion e)) true
     then assertion e::bucket true prior else bucket true prior)++bucket false out)
     (proof_rows es)(bucket true out++bucket false out)) in IH;now rewrite kind in IH.
Qed.

Definition inspect qp syntax proof word goal :=
 forallb (fun e=>negb(is_assertion(assertion e))) syntax &&
 forallb (fun e=>is_assertion(assertion e)) proof &&
 N.eqb word (packed proof) &&
 match monitor (program qp) [] syntax with
 | None=>false | Some table=>match monitor (program qp) table proof with
   | Some(f::_)=> is_assertion f && N.eqb f goal | _=>false end end.
Lemma monitor_append rules prior a b:monitor rules prior (a++b)=
 match monitor rules prior a with None=>None|Some table=>monitor rules table b end.
Proof. revert prior;induction a;intro prior;[reflexivity|cbn;destruct(check_entry rules prior a);auto]. Qed.
Theorem separate qp goal (theorem_goal:is_assertion goal=true):
 (exists p,QVerifierCode.verify(program qp)p goal=true) <->
 exists syntax proof word,inspect qp syntax proof word goal=true.
Proof.
 split.
 - intros [p accept];unfold QVerifierCode.verify in accept;destruct(unpack p)as [ls|];[|discriminate].
   unfold accepted in accept;destruct(run _ _ _)as [[|f out]|]eqn:ran;try discriminate;apply N.eqb_eq in accept;subst f.
   destruct(proj1(recoding _ _ _ _)ran) as [es [_ ok]].
   exists(syntax_rows es),(proof_rows es),(conventional es);unfold inspect.
   assert(s_ok:forallb (fun e=>negb(is_assertion(assertion e)))(syntax_rows es)=true).
   { apply forallb_forall;intros e here;apply filter_In in here;tauto. }
   assert(p_ok:forallb (fun e=>is_assertion(assertion e))(proof_rows es)=true).
   { apply forallb_forall;intros e here;apply filter_In in here;tauto. }
   pose proof(proj2(monitor_spec _ _ _ _)(syntax_pass qp _ _ _ ok)) as syntax_run.
   pose proof(proj2(monitor_spec _ _ _ _)(proof_pass qp _ _ _ ok)) as proof_run.
   change (monitor (program qp) [] (syntax_rows es)=Some(bucket false (goal::out))) in syntax_run.
   change (monitor (program qp) (bucket false (goal::out)) (proof_rows es)=
           Some(bucket true (goal::out)++bucket false (goal::out))) in proof_run.
   rewrite s_ok,p_ok,N.eqb_refl,syntax_run,proof_run.
   unfold bucket;cbn [filter];rewrite theorem_goal;cbn;now rewrite theorem_goal,N.eqb_refl.
 - intros [syn [proof [word seen]]];unfold inspect in seen.
   repeat rewrite andb_true_iff in seen;destruct seen as [[[_ _] _] seen].
   destruct(monitor _ [] syn) as [table|]eqn:sok;[|discriminate].
   destruct(monitor _ table proof) as [[|f out]|]eqn:pok;try discriminate.
   apply andb_true_iff in seen as [_ match_goal].
   assert (success:monitor(program qp)[](syn++proof)=Some(f::out)) by (now rewrite monitor_append,sok,pok).
   exists(pack(map erase(syn++proof)));unfold QVerifierCode.verify,accepted;rewrite roundtrip.
   assert(ran:run(program qp)[](map erase(syn++proof))=Some(f::out)) by
     (apply recoding;exists(syn++proof);split;[reflexivity|apply monitor_spec,success]).
   now rewrite ran.
Qed.
(** A concrete run. Generalize the predecessor derivation of the seventh
    axiom, forcing both of the proof-to-proof opcodes to read real addresses. *)
Fixpoint annotate rules prior (ls:list line) : option(list entry) :=
 match ls with []=>Some [] | (id,args)::rest=>
 match nth_error rules id with None=>None|Some c=>
 match addresses prior (map(actuals args)(premises c)) with None=>None|Some ptrs=>
 let f:=actuals args(head c) in
 option_map (cons(Entry f id args ptrs)) (annotate rules (f::prior) rest)
 end end end.
Definition example := annotate target [] (prefix++[line_at 43 [q7]]).
Definition pointer_log es := map (fun e=>(instruction e,map N.to_nat (references e)))
 (filter (fun e=> (instruction e =? 42)||(instruction e =? 43)) (proof_rows es)).
Example example_verified :
 match example with None=>false | Some es=>
 inspect true (syntax_rows es) (proof_rows es) (conventional es) (closed_number(thm(univ q7))) end =true.
Proof.
 set(compute_only:=fun es=> forallb (fun e=>negb(is_assertion(assertion e)))(syntax_rows es) &&
   forallb (fun e=>is_assertion(assertion e))(proof_rows es) &&
   match monitor target [] (syntax_rows es) with
   | None=>false | Some table=> match monitor target table (proof_rows es) with
     | Some(f::_ )=>is_assertion f && N.eqb f (closed_number(thm(univ q7))) | _=>false end end).
 assert (actual:match example with Some es=>compute_only es|None=>false end=true) by (vm_compute;reflexivity).
 destruct example as [es|];[|discriminate];unfold inspect,conventional;rewrite N.eqb_refl,andb_true_r;exact actual.
Qed.
Example example_pointers : option_map pointer_log example =
 Some [(42,[2;0]);(42,[3;1]);(42,[6;5]);(42,[8;4]);(42,[9;7]);(43,[10])].
Proof. vm_compute;reflexivity. Qed.
Print Assumptions example_pointers.
Print Assumptions separate.
Print Assumptions example_verified.
