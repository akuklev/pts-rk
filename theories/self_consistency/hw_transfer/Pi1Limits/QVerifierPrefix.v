(** A ground Hilbert certificate for Q7 in the literal predecessor calculus.
    Each line selects one clause and its numerical register values; premises
    must have appeared strictly earlier. *)
From Stdlib Require Import Lists.List NArith.NArith Bool.Bool Lia.
From Pi1Limits Require Import QVerifierRules.
Import ListNotations.
Unset Implicit Arguments.

Definition pairing (a b:N) : N := ((a+b)*(a+b)+a+1)%N.
Fixpoint number (env:nat->N) p : N :=
 match p with reg i=>env i | digit i=>N.of_nat i | next a=>N.succ(number env a)
 | pair a b=>pairing(number env a)(number env b)
 | tagged i a=>(16*number env a+N.of_nat i)%N end.
Definition closed_number:=number (fun _=>0%N).
Definition testb env g := match g with
 | less a b=>N.ltb (number env a) (number env b)
 | at_most a b=>N.leb (number env a) (number env b) end.
Definition line:Type:=(nat*list N)%type.
Definition execute rules prior (l:line) :=
 let '(index,args):=l in
 match nth_error rules index with
 | None=>None
 | Some c=>let env:=fun i=>nth i args 0%N in
   if Nat.eqb (length args) (slots c) && forallb (testb env) (tests c) &&
      forallb (fun p=>existsb (N.eqb (number env p)) prior) (premises c)
   then Some (number env (head c)) else None
 end.
Fixpoint run rules prior trace : option (list N) :=
 match trace with []=>Some prior | l::rest=>
 match execute rules prior l with None=>None | Some f=>run rules (f::prior) rest end end.
Definition accepted rules prior trace goal :=
 match run rules prior trace with Some (f::_) => N.eqb f goal | _ => false end.

Lemma pairing_injective a b c d : pairing a b=pairing c d -> a=c /\ b=d.
Proof. unfold pairing;intro E.
 destruct(N.lt_trichotomy (a+b)%N (c+d)%N) as [H|[H|H]];nia.
Qed.

Definition line_at i args : line := (i,map closed_number args).
Definition px:=pred(free 0).
Definition eqp:=eqt px px.
Definition hit:=eqt(s px)(free 0).
Definition ex_body:=univ(neg q7_body).
Definition missing:=neg(eqt (free 0) z).

Definition prefix : list line := [
 line_at 0 [(digit 0)];
 line_at 52 [(free 0)];
 line_at 56 [(free 0);px];
 line_at 36 [px];
 line_at 21 [px;px];
 line_at 12 [px];
 line_at 21 [(s px);(free 0)];
 line_at 1 [];
 line_at 21 [(free 0);z];
 line_at 21 [px;z];
 line_at 39 [eqp;hit;(eqt (free 0) z);(eqt px z)];
 line_at 42 [(qp7 (free 0) px);(imp eqp (imp missing hit))];
 line_at 42 [eqp;(imp missing hit)];
 line_at 12 [(free 0)];
 line_at 0 [(digit 1)];
 line_at 21 [(s (free 0));(free 1)];
 line_at 27 [q7_body];
 line_at 7 [(digit 0);px];
 line_at 14 [(digit 0);px;(free 0);px];
 line_at 8 [(digit 0);px;(digit 0)];
 line_at 23 [(digit 0);px;(s (free 0));(s px);(free 1);(free 0)];
 line_at 29 [(digit 0);px;q7_body;hit];
 line_at 35 [(neg q7_body);px;(neg hit)];
 line_at 9 [(neg q7_body)];
 line_at 40 [ex_body;hit];
 line_at 42 [(imp ex_body (neg hit));(imp hit (neg ex_body))];
 line_at 27 [(eqt (free 0) z)];
 line_at 27 [ex_body];
 line_at 41 [missing;hit;(neg ex_body)];
 line_at 42 [(imp missing hit);(imp (imp hit (neg ex_body)) (imp missing (neg ex_body)))];
 line_at 42 [(imp hit (neg ex_body));(imp missing (neg ex_body))] ].

Example predecessor_proof : accepted target [] prefix (closed_number (thm q7))=true.
Proof. vm_compute;reflexivity. Qed.
Print Assumptions pairing_injective.
Print Assumptions predecessor_proof.
