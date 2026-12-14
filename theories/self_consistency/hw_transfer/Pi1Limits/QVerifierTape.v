(** Arithmetic checker for the supplied proof word and its supplied run.
    Registers [c,d,last,B, sc,sd,slast, qc,qd, radix,word,packet].
    The three beta tapes store the proof digits, syntax instructions and
    successive quotients of word. Syntax has its own address space. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EAPredicateNormalization.
From Pi1Limits Require Import QVerifierRules QVerifierMatrix QVerifierSegment.
Import ListNotations.
Unset Implicit Arguments.

Definition proof_fact p := match p with tagged 14 _=>true|_=>false end.
Definition program (qp:bool) := if qp then target else source.
Definition numbered qp := combine (seq 0 (length(program qp))) (program qp).
Definition fields start count := map Var (seq start count).
Definition coords := fold_right pairing zero.
Definition strict i j := Not(le j i).
(** Under [k] local registers and the line-index binder. *)
Definition external k i := Var (k+S i).
Definition cell k (proof:bool) i value :=
 if proof then row (external k 0)(external k 1)i value
 else row (external k 4)(external k 5)i value.
Definition quotient k := row (external k 7)(external k 8).
Definition citation (proof:bool) k slots n (jp:nat*pattern) :=
 let '(j,p):=jp in
 let pointer:=Var(slots+j) in let annotation:=Var(slots+n+j) in
 And (if Bool.eqb proof (proof_fact p)
      then strict pointer (Var k) else le pointer (external k 6))
     (cell k (proof_fact p) pointer (pairing (code p) annotation)).
Definition instruction_cell (proof:bool) (indexed:nat*clause) :=
 let '(id,c):=indexed in let a:=slots c in let n:=length(premises c) in
 let k:=a+n+n+2 in let i:=Var k in
 let meta:=pairing (numeral id) (pairing (coords(fields 0 a)) (coords(fields a n))) in
 let digit:=pairing(code(head c)) meta in
 let before:=Var(a+n+n) in let after:=Var(S(a+n+n)) in
 bind k 0 (every
  ([cell k proof i digit] ++
    (if proof then [strict digit (external k 9);quotient k i before;
       quotient k (succ i) after;Eq before (add (mul after (external k 9)) digit)] else []) ++
    map guard (tests c) ++
    map (citation proof k a n) (combine (seq 0 n) (premises c)))).
Definition alternatives qp (proof:bool) :=
 some (map (instruction_cell proof)
  (filter (fun indexed=>Bool.eqb proof (proof_fact(head(snd indexed)))) (numbered qp))).
Definition accepts qp := every [
 Eq (Var 11) (pairing (Var 9) (Var 10)); strict (succ zero) (Var 9);
 row (Var 7)(Var 8) zero (Var 10);row (Var 7)(Var 8)(succ(Var 2))(succ zero);
 bounded_exists (Var 3) (row (Var 1)(Var 2)(Var 3)(pairing (code contradiction)(Var 0)));
 bounded_forall (Var 2)(alternatives qp true);
 bounded_forall (Var 6)(alternatives qp false)].

Lemma cell_bounded k b i value : bounded(cell k b i value).
Proof. destruct b;apply remainder_formula_bounded. Qed.
Lemma cite_bounded b k a n jp : bounded(citation b k a n jp).
Proof. destruct jp;apply arithmetic_bounded_and;[destruct(Bool.eqb _ _);repeat constructor|apply cell_bounded]. Qed.
Lemma instruction_bounded b idx : bounded(instruction_cell b idx).
Proof.
 destruct idx as [id c];unfold instruction_cell;apply bounded_bind,bounded_every.
 cbn [app];constructor;[apply cell_bounded|].
 apply Forall_app;split.
 - destruct b;repeat constructor || apply remainder_formula_bounded.
 - apply Forall_app;split;apply Forall_forall;intros f inf;apply in_map_iff in inf as [p [<- _]].
   + destruct p;repeat constructor.
   + apply cite_bounded.
Qed.
Lemma alternatives_bounded qp b: bounded(alternatives qp b).
Proof. apply bounded_some,Forall_forall;intros f inf;apply in_map_iff in inf as [p [<- _]];apply instruction_bounded. Qed.
Theorem small qp : bounded(accepts qp).
Proof.
 apply bounded_every;repeat (apply Forall_cons;[solve [apply remainder_formula_bounded|
 apply bounded_forall_bounded,alternatives_bounded|apply bounded_exists_bounded,remainder_formula_bounded|
 repeat constructor]|]);constructor.
Qed.
Theorem certified qp : formula_wf TEA (accepts qp)=true /\ scoped 12 (accepts qp)=true /\
 pure(accepts qp)=true.
Proof. destruct qp;vm_compute;auto. Qed.

(** The only proof-to-proof premise reads are MP and generalization;
    all reads of the separate syntax verifier stay in its own tape. *)
Definition shape_of c := (proof_fact(head c),map proof_fact(premises c)).
Example proof_dependencies qp :
 map (fun ir=>(fst ir, snd(shape_of(snd ir))))
  (filter (fun ir=>existsb proof_fact(premises(snd ir))) (numbered qp))
 = [(42,[true;true]);(43,[true])].
Proof. destruct qp;reflexivity. Qed.
Example inference_rules qp :
 nth_error (program qp) 42=Some(rule 2 [thm(imp x y);thm x] (thm y)) /\
 nth_error (program qp) 43=Some(rule 1 [thm x] (thm(univ x))).
Proof. destruct qp;split;reflexivity. Qed.

Print Assumptions small.
Print Assumptions certified.
Print Assumptions proof_dependencies.
Print Assumptions inference_rules.
