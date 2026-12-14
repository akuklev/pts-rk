(** The stream model can refute a parameterized removal rule, but it
    satisfies every standard-true closed arithmetic Pi1 sentence in the
    published language. This also covers nonstandard stream parameters. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert ArithmeticSemantics EAInterpretation HSetSemantics
 HFiniteMarginSemantics EARelationalSemantics EASumSemantics SumRelationalSemantics
 EANativeFiniteSemantics EAPredicateCut EACutSumSemantics.
From Pi1Models Require Import Arithmetic Bounded Model.
From Pi1Models Require Filter.
From CutTransfer Require Ground Transfer.
From Pi1Reflection Require StandardPart Ordinary Equations.
From Pi1Reification Require Cuts.
From Pi1Comparison Require Padding.
Local Open Scope nat_scope.
Unset Implicit Arguments.

Definition standard q := forall v,formula_denote v(StandardPart.flat q).

Lemma digitize n (v:valuation)(q:formula)(sc:scoped n q=true):
 let xs:=map(fun i=>N.to_nat(v i))(seq 0 n) in
 formula_denote (Ground.assignment xs) q <-> formula_denote v q.
Proof.
 intros xs;pose(sub:=fun i=>if i<?n then Var i else zero).
 assert(eq:subst sub q=q).
 { transitivity(subst Var q);[|apply subst_id]. apply(subst_ext_scoped n);[|exact sc].
   intros i fit;unfold sub;now rewrite (proj2(Nat.ltb_lt _ _)fit). }
 rewrite <-eq at 1 2;rewrite !formula_denote_subst. apply formula_denote_ext;intro i.
 unfold sub;destruct(i<?n)eqn:fit;[|reflexivity].
 apply Nat.ltb_lt in fit;change(Ground.assignment xs i=v i);unfold Ground.assignment,xs.
 assert(slot:nth i (map(fun j=>N.to_nat(v j))(seq 0 n)) 0=N.to_nat(v i)).
 { transitivity(nth i(map(fun j=>N.to_nat(v j))(seq 0 n))(N.to_nat(v 0))).
   - apply nth_indep;rewrite length_map,length_seq;exact fit.
   - rewrite (map_nth (fun j=>N.to_nat(v j)) (seq 0 n) 0 i),seq_nth by assumption;reflexivity. }
 rewrite slot;apply N2Nat.id.
Qed.

Lemma typed_standard (classic:h_classical) n q m b (bp:bounded q)(wf:formula_wf TPred q=true)
 (sc:scoped n q=true)(value:Transfer.closed_at(Transfer.classifier(hfm_prefix n q)m b)):
 standard q.
Proof.
 intro v;pose(xs:=map(fun i=>N.to_nat(v i))(seq 0 n)).
 assert(len:length xs=n)by(unfold xs;rewrite length_map,length_seq;reflexivity).
 apply(proj1(digitize n v _ (StandardPart.scope _ _ sc))).
 apply(proj2(StandardPart.standard _ _)),(proj1(Equations.equation q bp (Ground.assignment xs))).
 apply(Equations.from_inhabitant classic m b xs q bp wf);[now rewrite len|].
 unfold Ground.sentence;now rewrite len.
Qed.

Theorem stream_accepts (classic:h_classical) q (bp:bounded q)(wf:formula_wf TPred q=true)
 (truth:standard q) : forall rho,er_formula_denote Arithmetic.model rho(StandardPart.flat q).
Proof.
 intro rho;apply(proj2(Bounded.transfer classic _ (StandardPart.bounded_flat _ bp) rho (StandardPart.language _ wf))).
 apply Filter.all;intro i;apply truth.
Qed.

Theorem arbitrary_witness (classic:h_classical) n q m b (bp:bounded q)(wf:formula_wf TPred q=true)
 (sc:scoped n q=true)(value:Transfer.closed_at(Transfer.classifier(hfm_prefix n q)m b)):
 forall rho, er_formula_denote Arithmetic.model rho(StandardPart.flat(hfm_prefix n q)).
Proof.
 assert(flat:StandardPart.flat(hfm_prefix n q)=hfm_prefix n(StandardPart.flat q))by(clear sc value;induction n;cbn [hfm_prefix StandardPart.flat];congruence).
 rewrite flat;apply(proj2(Padding.all_prefix Arithmetic.model (Model.ea classic) _ _)).
 exact(stream_accepts classic q bp wf (@typed_standard classic n q m b bp wf sc value)).
Qed.
Print Assumptions stream_accepts.
Print Assumptions arbitrary_witness.
