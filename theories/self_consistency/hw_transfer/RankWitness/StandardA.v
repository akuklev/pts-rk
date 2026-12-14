(** The standard parameter restricts only the outer set. In particular b and
    its members still range over the actual internally selected carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Selector.
From Uniform Require Standard.
From UniformEmpty Require Carrier.
From HierarchyTest Require Readback Graphs Language Names.
From RankWitness Require Stopped Continuing StandardMember.
Import ListNotations FirstOrder FunctionalSyntax Language.
Local Abbreviation num i := (numeral i).
Local Abbreviation rank := Readback.rank.
Local Abbreviation first d := (conjunction_left _ _ _ _ d).
Local Abbreviation second d := (conjunction_right _ _ _ _ d).
Definition at_code {n} (env:nat->term n) x :=
 L.set (L.set env 10 (num x)) 11 (num (rank x)).

Theorem stopped {n} G (env:nat->term n) (g cap:term n) x
 (stop:derives G(Selector.boundary g)) (size:derives G(Selector.level g cap))
 (ad:derives G(Graphs.admitted (Carrier.segment cap) (env 12)(env 13))) :
 derives G (read (Carrier.segment cap) (at_code env x)
    (arrow Stopped.premise Stopped.conclusion)).
Proof.
 apply implication_intro.
 set (left:=read (Carrier.segment cap) (at_code env x) Stopped.premise).
 pose proof (StandardMember.stopped (left::G) g cap x (env 12)(env 13)
   (under _ _ _ stop) (under _ _ _ size) (under _ _ _ ad) (first (here_rule G left))) as pkt.
 apply (Stopped.write _ _ _ (num (StandardMember.witness x))(num(rank(StandardMember.witness x)))).
 - exact (first pkt).
 - exact (first (second pkt)).
 - exact (second (second pkt)).
Qed.

Definition base {n} (env:nat->term n) x := L.set (at_code env x) 12 zero.
Theorem continuing {n} G (env:nat->term n) x
 (ad:derives G (read Carrier.cut env (Names.valid Continuing.b))) :
 derives G (read Carrier.cut (base env x) (arrow Continuing.premise Continuing.conclusion)).
Proof.
 apply implication_intro.
 set(left:=read Carrier.cut (base env x) Continuing.premise).
 pose proof (StandardMember.continuing (left::G) x (env 13)(env 14)
  (under _ _ _ (first ad)) (first (first (here_rule G left)))) as pkt.
 apply (Continuing.write _ _ (num(StandardMember.witness x))(num(rank(StandardMember.witness x))) zero).
 - apply conjunction_intro;[exact(first pkt)|apply Uniform.Standard.all_standard with (k:=0)].
 - apply conjunction_intro;[exact(Graphs.full_edge _ _ _ _ _ (first(second pkt)))|].
   apply disjunction_right,conjunction_intro.
   + apply implication_intro,under;exact(first(second pkt)).
   + apply implication_intro,source_ex_falso.
     eapply implication_elim;[apply here_rule|apply equality_refl].
 - exact(second(second pkt)).
Qed.
Print Assumptions stopped.
Print Assumptions continuing.
