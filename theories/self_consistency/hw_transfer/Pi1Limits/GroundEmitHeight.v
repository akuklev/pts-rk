(** Each fixed source guard and query costs a constant number of extra
    tower levels over the stage supplying the finite carrier. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From AppendixA Require Import FiniteCodes.
From CutTransfer Require Prefix.
From FiniteReflection Require Diagram.
From Pi1Limits Require Import GroundEmitCode GroundEmitCounter.
From Pi1Limits Require FiniteCost FiniteCostHeight.
Unset Implicit Arguments.

Definition fixed stage p :=
 let g:=Prefix.stage stage in let a:=layout g p in
 Nat.max (FiniteCostHeight.static g p) (Nat.max (fields a) (depth a)).

Theorem above_carrier k stage p h
 (carrier:Diagram.D.size k<=tower h) (syntax:fixed stage p<=tower h) :
 code k stage p < tower (32+h).
Proof.
 set (g:=Prefix.stage stage);set (a:=layout g p);set (b:=S.Packed.payload k g p).
 assert (f:fields a<=tower h) by (unfold fixed in syntax;unfold a,g;lia).
 assert (d:depth a<=tower h) by (unfold fixed in syntax;unfold a,g;lia).
 assert (s:FiniteCostHeight.static g p<=tower h) by (unfold fixed in syntax;unfold g;lia).
 destruct (FiniteCostHeight.tables_paid _ _ _ _ carrier s) as [_ [_ payload]];fold b in payload.
 assert (base:b+2<=tower(28+h)).
 { pose proof(tower_step(26+h));pose proof(tower_step(S(26+h))). change (b+2<=tower(S(S(26+h))));lia. }
 assert (power:Diagram.D.size k ^ depth a<=tower(4+h)) by now apply FiniteCost.power_height.
 assert (exponent:fields a * Diagram.D.size k^depth a <= tower(7+h)).
 { apply (FiniteCost.product_height _ _ (4+h));[|exact power].
   eapply Nat.le_trans;[exact f|apply tower_mono;lia]. }
 pose proof(cost k stage p)as actual;rewrite Diagram.radix in actual;fold g a b in actual.
 eapply Nat.lt_le_trans;[exact actual|]. apply (FiniteCost.power_height _ _ (28+h));
   [exact base|eapply Nat.le_trans;[exact exponent|apply tower_mono;lia]].
Qed.

Definition margin stage p := 33+fixed stage p.
Corollary additive k stage p : code k stage p < tower(k+margin stage p).
Proof.
 apply Nat.lt_le_trans with (tower(32+(S k+fixed stage p))).
 - apply above_carrier.
   + unfold Diagram.D.size. apply tower_mono;lia.
   + eapply Nat.le_trans;[apply FiniteCost.digit|apply tower_mono;lia].
 - apply tower_mono;unfold margin;lia.
Qed.
Print Assumptions above_carrier.
Print Assumptions additive.
