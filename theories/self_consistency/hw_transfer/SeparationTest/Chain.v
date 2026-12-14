(** On the physical ten-register tuple the ordinal graph is the diagonal.
    Its columns satisfy the successor check up to the exact score k. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From OrdinalTable Require Check.
From ModelPacking Require Reflection.
From SeparationTest Require OrdinalRows.

Local Ltac row_fact := rewrite Validation.row_iff by (first [discriminate|intros;reflexivity]).
Local Ltac enter i fit := apply Reflection.all_eval;[discriminate|intros i fit].
Local Ltac expose := cbn [Validation.holds value set Nat.eqb] in *.

Lemma ordinal k i a (I:i<=k)(A:a<=k) :
 Validation.entry (OrdinalRows.tuple k 2)(OrdinalRows.tuple k 9)i a <-> i=a.
Proof. exact(OrdinalRows.image k i a I A). Qed.
Lemma member k i a (I:i<=k)(A:a<=k) :
 Validation.entry (OrdinalRows.tuple k 2)(OrdinalRows.tuple k 3)i a <-> i<a.
Proof. exact(OrdinalRows.member k i a I A). Qed.

Theorem validated k v (score:v 0=k)(top:v 1=k)
 (per:v 2=OrdinalRows.tuple k 2)(mem:v 3=OrdinalRows.tuple k 3)
 (diag:v 9=OrdinalRows.tuple k 9) : Validation.holds v Check.validator.
Proof.
 unfold Check.validator;split.
 - unfold Check.base;split;[change(0<=v 1);lia|split].
   + unfold Check.ord;row_fact;cbn [value];rewrite per,diag;apply ordinal;lia.
   + unfold Check.empty_column,Check.top;enter z fit. unfold Not,Check.mem;cbn [Validation.holds].
     row_fact;expose;rewrite per,mem,member by lia;lia.
 - split.
   + unfold Check.total,Check.score,Check.top;enter i fit.
     apply Reflection.ex_eval;[discriminate|exists i;split].
     * expose;lia.
     * unfold Check.ord;row_fact;expose;rewrite per,diag;apply ordinal;lia.
   + split.
     * unfold Check.function,Check.score,Check.top;enter i fi;enter a fa;enter b fb.
       unfold Check.ord;cbn [Validation.holds];repeat row_fact;expose.
       rewrite per,diag,!ordinal by lia;lia.
     * unfold Check.step,Check.score,Check.top;enter i fi;intro next;enter a fa;enter b fb.
       unfold Check.ord;cbn [Validation.holds];repeat row_fact;expose.
       rewrite per,diag,!ordinal by lia;intros [<- <-].
       unfold Check.insert_column,Check.top;enter z fz.
       unfold Check.iff_,Check.mem;cbn [Validation.holds];repeat row_fact;expose.
       rewrite per,mem,!member by lia;lia.
Qed.
Print Assumptions validated.
