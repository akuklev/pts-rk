(** Four arithmetic registers [code; spacing; last; bound]. The i-th line
    is the remainder of code modulo 1+(i+1)*spacing (Goedel beta).
    A clause instance must read each premise at a strictly earlier line.
    All auxiliary registers are bounded; the verifier uses only + and *. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EAPredicateNormalization.
From Pi1Limits Require Import QVerifierRules QVerifierPrefix.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint numeral i := match i with O=>zero | S j=>succ (numeral j) end.
Definition pairing a b := succ(add (mul (add a b) (add a b)) a).
Fixpoint code p := match p with
 | reg i=>Var i | digit i=>numeral i | next a=>succ(code a)
 | pair a b=>pairing (code a) (code b)
 | tagged i a=>add (mul (numeral 16) (code a)) (numeral i) end.
Definition yes:=Eq zero zero.
Definition no:=Not yes.
Definition every:=fold_right And yes.
Definition some:=fold_right Or no.
Definition row c d i f:=remainder_formula c (succ(mul (succ i) d)) f.
Definition earlier c d i f:=bounded_exists i
 (And (Not(le (ren_term S i) (Var 0))) (row (ren_term S c) (ren_term S d)
   (Var 0) (ren_term S f))).
Definition guard g:=match g with less a b=>Not(le (code b) (code a))
 | at_most a b=>le (code a) (code b) end.
Fixpoint bind (count depth:nat) body := match count with
 | O=>body | S n=>bounded_exists (Var (depth+4)) (bind n (S depth) body) end.
Definition application c :=
 let k:=slots c in let i:=Var k in let tab:=Var (S k) in let d:=Var(S(S k)) in
 bind k 0 (And (row tab d i (code (head c)))
   (every (map guard (tests c) ++ map (fun p=>earlier tab d i (code p)) (premises c)))).
Definition options cs:=some (map application cs).
Definition source_line:=options source.
Definition exported:=row (Var 1) (Var 2) (Var 0) (code(thm q7)).

(** The target packet consists of [prefix] followed by the beta table.
    The second segment may cite the checked last line of the first segment.
    This is a real earlier-line citation; [QVerifierSplice.proof_translation]
    gives the alternative native format with the prefix inlined at each use. *)
Definition target_line:=Or (options target)
 (if accepted target [] prefix (closed_number(thm q7)) then exported else no).
Definition trace line:=And (row (Var 0) (Var 1) (Var 2) (code contradiction))
 (bounded_forall (Var 2) line).
Definition refutes (qp:bool):=trace (if qp then target_line else source_line).
Definition ordinary qp:=epn_all 4 (Not(refutes qp)).

(** Syntax certification factors out the concrete rule list. *)
Lemma bounded_some xs : Forall bounded xs -> bounded(some xs).
Proof. intro H;induction H;[repeat constructor|unfold some in *;simpl;unfold Or;auto using B_Imp,B_Not]. Qed.
Lemma bounded_every xs : Forall bounded xs -> bounded(every xs).
Proof. intro H;induction H;[constructor|apply arithmetic_bounded_and;assumption]. Qed.
Lemma bounded_bind k d f : bounded f -> bounded(bind k d f).
Proof. revert d;induction k;intros d ok;[exact ok|apply bounded_exists_bounded,IHk,ok]. Qed.
Lemma bounded_options cs: bounded(options cs).
Proof.
 apply bounded_some,Forall_forall;intros f inf;apply in_map_iff in inf as [c [<- _]].
 unfold application;apply bounded_bind,arithmetic_bounded_and;[apply remainder_formula_bounded|].
 apply bounded_every,Forall_app;split;apply Forall_forall;intros p hp;apply in_map_iff in hp as [g [<- _]].
 - destruct g;repeat constructor.
 - apply bounded_exists_bounded,arithmetic_bounded_and;[repeat constructor|apply remainder_formula_bounded].
Qed.
Lemma bounded_refutes qp:bounded(refutes qp).
Proof. apply arithmetic_bounded_and;[apply remainder_formula_bounded|].
 apply bounded_forall_bounded;destruct qp;[|apply bounded_options].
 unfold target_line;unfold Or;apply B_Imp;[apply B_Not,bounded_options|].
 rewrite predecessor_proof;apply remainder_formula_bounded.
Qed.
Print Assumptions bounded_refutes.
