(** Build all three numerical input tapes from the accepted binary proof.
    They can be supplied *externally* in the countertuple. No internal CRT
    existence in the logarithmic subcut is required for readback. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith ZArith.ZArith Bool.Bool Lia.
From Hw Require Import BinaryCodec.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix QVerifierCode QVerifierDigits
 QVerifierPointers QVerifierExecution QVerifierWordCost QVerifierResidues.
Import ListNotations.
Unset Implicit Arguments.

Record tape := Tape {dividend:N;spacing:N}.
Definition tabulate (rows:list N) :=
 let zs:=map Z.of_N rows in
 let d:=QVerifierResidues.spacing (length zs)(maximum zs) in
 Tape (Z.to_N(QVerifierResidues.dividend d 0 zs))(Z.to_N d).
Definition lookup t i :=
 (dividend t mod (1+N.of_nat(S i)*spacing t))%N.
Theorem lookup_written rows i r : nth_error rows i=Some r -> lookup(tabulate rows)i=r.
Proof.
 intro hi;set(zs:=map Z.of_N rows).
 assert (positive:Forall (fun v=>(0<=v)%Z) zs).
 { apply Forall_forall;intros v member;apply in_map_iff in member as [n [<- _]];lia. }
 destruct(make_tape zs positive) as [range all].
 assert (dpos:(0<QVerifierResidues.spacing (length zs)(maximum zs))%Z).
 { unfold QVerifierResidues.spacing;pose proof(factorial_positive(length zs)).
   assert((0<=maximum zs)%Z) by (destruct zs;[reflexivity|cbn [maximum fold_right];
     inversion positive;subst;eapply Z.le_trans;[eassumption|apply Z.le_max_l]]).
   nia. }
 assert (member:nth_error zs i=Some(Z.of_N r)).
 { unfold zs;rewrite nth_error_map,hi;reflexivity. }
 specialize (all i _ member). apply N2Z.inj;unfold lookup,tabulate;fold zs;cbn [dividend spacing].
 rewrite N2Z.inj_mod,N2Z.inj_add,N2Z.inj_mul,nat_N_Z,Z2N.id,Z2N.id by lia;exact all.
Qed.

Definition syntax_rows es:=filter (fun e=>negb(is_assertion(assertion e))) es.
(** A trailing unconditional [tm zero] permits an inclusive last index
    even for a proof having no syntax premises; earlier addresses are stable. *)
Definition zero_line:=Entry (closed_number(tm z)) 1 [] [].
Fixpoint suffixes d es := match es with
 | []=>[1%N] | e::rest=>digits d (e::rest)::suffixes d rest end.
Lemma suffix_at d es i e : nth_error es i=Some e ->
 exists after, nth_error (suffixes d es) i=Some((after*d+digit_of e)%N) /\
 nth_error (suffixes d es) (S i)=Some after.
Proof.
 revert i;induction es as [|a es IH];intros [|i] hi;try discriminate.
 - injection hi as ->;exists(digits d es);split;[reflexivity|destruct es;reflexivity].
 - exact(IH i hi).
Qed.
Lemma boundary d es :
 nth_error(suffixes d es) 0=Some(digits d es) /\
 nth_error(suffixes d es)(length es)=Some 1%N.
Proof. split;[destruct es;reflexivity|induction es;[reflexivity|exact IHes]]. Qed.

Record execution := Run { proof_word:N; radix_used:N; payload:N;
 hilbert:tape; syntax:tape; quotients:tape }.
Definition write es :=
 let proof:=proof_rows es in let d:=radix proof in
 Run (conventional es) d (digits d proof) (tabulate(map digit_of proof))
 (tabulate(map digit_of (syntax_rows es++[zero_line]))) (tabulate(suffixes d proof)).
Theorem visible es :
 let t:=write es in let proof:=proof_rows es in
 proof_word t=QVerifierPrefix.pairing (radix_used t)(payload t) /\
 lookup(quotients t)0=payload t /\ lookup(quotients t)(length proof)=1%N /\
 (forall i e,nth_error proof i=Some e ->
  lookup(hilbert t)i=digit_of e /\
  (digit_of e<radix_used t)%N /\
  lookup(quotients t)i=(lookup(quotients t)(S i)*radix_used t+digit_of e)%N) /\
 (forall i e,nth_error(syntax_rows es++[zero_line]) i=Some e -> lookup(syntax t)i=digit_of e).
Proof.
 intros t proof;split;[reflexivity|].
 destruct(boundary (radix proof) proof) as [start stop].
 split;[apply lookup_written,start|]. split;[apply lookup_written,stop|]. split.
 - intros i e he;split;[apply lookup_written;change (nth_error(map digit_of proof)i=Some(digit_of e));rewrite nth_error_map,he;reflexivity|].
   split;[eapply(proj1(Forall_forall _ _)(proj1(radix_fits proof)));apply(nth_error_In proof i),he|].
   destruct(suffix_at (radix proof) proof i e he) as [q [before after]].
   change (lookup(tabulate(suffixes (radix proof) proof)) i=
     (lookup(tabulate(suffixes(radix proof)proof))(S i)*radix proof+digit_of e)%N).
   now rewrite(lookup_written _ _ _ before),(lookup_written _ _ _ after).
 - intros i e hi;apply lookup_written;rewrite nth_error_map,hi;reflexivity.
Qed.

Theorem from_binary qp p goal :
 let rules:=if qp:bool then target else source in
 QVerifierCode.verify rules p goal=true ->
 exists es,valid rules (proof_word(write es)) es goal=true /\
 (proof_word(write es)<=power((8*4096)*S(length(code_bits p))*S(length(code_bits p))))%N.
Proof.
 intros rules;unfold QVerifierCode.verify;destruct(unpack p) as [ls|] eqn:parse;[|discriminate].
 unfold accepted;destruct(run rules [] ls) as [[|f rest]|] eqn:run_ok;try discriminate.
 intro last;destruct(proj1(recoding _ _ _ _)run_ok) as [es [order proof]].
 exists es;split.
 - unfold valid;cbn [write proof_word];rewrite N.eqb_refl,(proj2(monitor_spec _ _ _ _)proof);exact last.
 - rewrite(canonical p ls parse);exact(conventional_fee qp ls (f::rest) es order proof).
Qed.
Theorem to_binary rules es goal : valid rules (proof_word(write es)) es goal=true ->
 QVerifierCode.verify rules (pack(map erase es)) goal=true.
Proof.
 intro ok;apply andb_true_iff in ok as [_ used].
 destruct(monitor rules [] es) as [[|f rest]|] eqn:run_ok;try discriminate.
 apply monitor_spec in run_ok.
 assert (trace:run rules [] (map erase es)=Some(f::rest)) by (apply recoding;exists es;auto).
 unfold QVerifierCode.verify,accepted;rewrite roundtrip,trace;exact used.
Qed.
Print Assumptions lookup_written.
Print Assumptions visible.
Print Assumptions from_binary.
Print Assumptions to_binary.
