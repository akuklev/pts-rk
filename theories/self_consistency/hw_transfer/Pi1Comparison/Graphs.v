(** Inputs zero and one are shared by every graph. Each output gets its own
    slot. A fourth test is a genuine bounded universal on the shared input. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lists.List Lia.
From Hw Require Import Theories Syntax EAInterpretation ArithmeticSemantics HSetSemantics.
From Pi1Reflection Require Predicate StandardPart.
From CutTransfer Require Ground Transfer.
From Pi1Comparison Require Import Diagram Reflection.
Import ListNotations.
Local Open Scope nat_scope.
Unset Implicit Arguments.

Inductive kind := addition | multiplication | exponential | interval.
Definition atom k out :=
 match k with
 | addition=>Rel3 0 (Var 0)(Var 1)(Var out)
 | multiplication=>Rel3 1 (Var 0)(Var 1)(Var out)
 | exponential=>Rel2 2 (Var 1)(Var out)
 | interval=>All(Imp(le(Var 0)(Var 1))(le(Var 0)(Var(S out))))
 end.
Definition field (k:nat->kind) count i := atom (k i) (if i<?count then 2+i else 0).
Definition true_output k := match k with addition|exponential=>2|_=>1 end.

Lemma bounded_fields k n i :bounded(field k n i).
Proof. unfold field;destruct(k i);cbn;constructor;try reflexivity;constructor. Qed.
Lemma language_fields k n i :formula_wf TPred(field k n i)=true.
Proof. unfold field;destruct(k i);reflexivity. Qed.
Lemma scope_fields k n i :scoped(2+n)(field k n i)=true.
Proof.
 unfold field;destruct(k i);destruct(i<?n)eqn:fit;try reflexivity;
 apply Nat.ltb_lt in fit;cbn [scoped scoped_term atom le];repeat rewrite andb_true_iff;
 repeat split;try reflexivity;apply Nat.ltb_lt;lia.
Qed.
Lemma realizes k p :independent (2+width p) (field k (width p)) p.
Proof.
 intro v;pose (out:=fun i=>if v i then true_output(k i) else 0).
 pose(xs:=1::1::map out(seq 0(width p))). exists xs;split.
 - unfold xs;cbn [length];rewrite length_map,length_seq;lia.
 - intros i fit;unfold field;rewrite(proj2(Nat.ltb_lt _ _)fit).
   assert(slot:nth (2+i) xs 0=out i).
   { change(nth i(map out(seq 0(width p)))0=out i).
     transitivity(nth i(map out(seq 0(width p)))(out 0));
       [apply nth_indep;rewrite length_map,length_seq;exact fit|].
     rewrite map_nth,seq_nth by assumption;now rewrite Nat.add_0_l. }
   assert(val:Ground.assignment xs (2+i)=N.of_nat(out i))by(unfold Ground.assignment;now rewrite slot).
   assert(one0:Ground.assignment xs 0=1%N)by reflexivity.
   assert(one1:Ground.assignment xs 1=1%N)by reflexivity.
   destruct(k i)eqn:op;cbn [atom Predicate.characteristic term_denote];
   unfold extend_valuation;rewrite ?val,?one0,?one1;
   unfold out;rewrite ?op;destruct(v i)eqn:bit;try reflexivity.
   all: unfold Ground.assignment in *;cbn in slot |- *;rewrite slot;unfold out;rewrite bit,?op;reflexivity.
Qed.

Definition forward_graphs two k p m b := @Reflection.forward two (2+width p) (field k(width p)) p m b
 (bounded_fields k (width p))(realizes k p).
Definition reverse_graphs (classic:h_classical) k p m b := @Reflection.reverse classic
 (2+width p)(field k(width p))p m b (bounded_fields k (width p))(language_fields k (width p))
 (scope_fields k (width p))(realizes k p).
Print Assumptions realizes.
Print Assumptions forward_graphs.
Print Assumptions reverse_graphs.
