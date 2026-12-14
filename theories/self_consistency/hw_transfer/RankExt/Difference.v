(** The R deduction supplies a distinguishing admitted member, with its own
    rank, even when the two parameters have the same leading binary digit. *)
From Stdlib Require Import Lists.List.
From RankCut Require Kernel.
From RankExt Require Import Restriction Inherit.
From RankExt Require Law Ranks.
Import ListNotations.
Definition row:=iffH(member 4 5 2 3)(member 4 5 0 1).
Definition witness:=some 4(some 5(both(named true 4 5)(notp row))).
Theorem distinguish :seq [notp(old(Kernel.eqv 2 0));named true 2 3;named true 0 1] witness.
Proof.
 apply dne;assume.
 apply(have _ (observation true)).
 { gen;gen;assume;apply dne;assume;apply(applyA _ witness);[hyp|].
   apply offer,offer,pair;hyp. }
 apply(applyA _ (old(Kernel.eqv 2 0)));[hyp|].
 apply(hleft _ _ (old(Kernel.eqv 3 1))).
 apply(applyA _ (observation true));[|hyp].
 apply(hright _ (arrow(old Ranks.identity)(observation true))).
 apply(applyA _ (named true 2 3));[apply(use_at _ 3),(use_at _ 2)|hyp].
 apply(applyA _ (named true 0 1));[apply(use_at _ 1),(use_at _ 0);from_list Law.extensional|hyp].
Qed.
Print Assumptions distinguish.
