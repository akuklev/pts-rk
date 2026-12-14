(** In an ordinal column, the presence of 1 forces the presence of 0.
    Separation on 2 by equality to 1 requests the opposite pattern. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import HSetoidSemantics.
From SeparationTest Require Source.

Definition meet (A B:Prop) := ~ (A -> ~ B).
Definition equivalent (A B:Prop) := meet (A->B) (B->A).
Lemma forbidden (M0 M1 B0 B1 E0 E1 : Prop)
 (down:M1->M0) (include1:B1) (at1:E1) (at0:~E0) :
 equivalent M0 (meet B0 E0) -> equivalent M1 (meet B1 E1) -> False.
Proof. unfold equivalent,meet;tauto. Qed.

Theorem no_slice (M:h_setoid_structure) rho (z0 z1:hs_carrier M)
 (down:forall y, hs_membership M z1 y -> hs_membership M z0 y)
 (include1:hs_membership M z1 (rho 0)) (at1:hs_equality M z1 (rho 1))
 (at0:~hs_equality M z0 (rho 1)) : ~ hs_formula_denote M rho Source.law.
Proof.
 rewrite Source.literal. intros ex;apply ex;intros y spec.
 exact (forbidden _ _ _ _ _ _ (down y) include1 at1 at0 (spec z0) (spec z1)).
Qed.

Definition point k := {x:nat | x<=k}.
Definition val {k} (x:point k) := proj1_sig x.
Definition at_index k i (fit:i<=k) : point k := exist _ i fit.
Definition structure k : h_setoid_structure :=
 {| hs_carrier:=point k; hs_equality:=fun x y=>val x=val y;
    hs_membership:=fun x y=>val x<val y; hs_hierarchy:=fun x=>x;
    hs_default:=at_index k 0 (Nat.le_0_l k) |}.
Theorem false_at k (two:2<=k) (rho:hs_valuation(structure k)) :
 ~ hs_formula_denote (structure k) rho Source.claim.
Proof.
 intro asserted. pose (one:=at_index k 1 ltac:(lia)). pose (base:=at_index k 2 two).
 pose (env:=hs_extend (structure k) base (hs_extend (structure k) one rho)).
 apply (no_slice (structure k) env (at_index k 0 (Nat.le_0_l k)) one).
 - intros y inc;change (1<val y) in inc;change (0<val y);lia.
 - change (1<2);lia.
 - reflexivity.
 - discriminate.
 - exact(asserted one base).
Qed.
Print Assumptions no_slice.
Print Assumptions false_at.
