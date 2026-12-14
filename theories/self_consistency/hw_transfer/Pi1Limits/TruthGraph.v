(** Every subformula has its own relation. The only hypotheses on those
    relations are the two directions of its immediate defining equation. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFunctionalFormulaLogic.
From Pi1Stages Require GraphRank EquationalGraph TowerMotive.
From Pi1Limits Require Import TruthTyping.
Import DirectRKernel.Core DirectRStructural.Structural DirectRCodes.Codes NegativeLogic ListNotations.
Unset Implicit Arguments.

Fixpoint clauses {n} L(e:frame n)i xs :=match xs with
 | []=>read L e 0
 | a::rest=>let c:=T.instruction i a in Arrow (quantify L L e i c true)
    (Arrow(quantify L L e i c false)(clauses L e (S i) rest)) end.

Lemma size_pos a:0<T.size a.
Proof. destruct a;cbn;lia. Qed.
Lemma in_bounds p i a (hit:nth_error(T.entries p)i=Some a):
 i+T.size a<=T.size p.
Proof.
 destruct(T.subtree _ _ _ hit)as (pre & post & eq & len).
 rewrite <-(T.length_entries p),eq,!length_app,len,T.length_entries;lia.
Qed.
Lemma paid p i a (hit:nth_error(T.entries p)i=Some a):
 i<T.size p /\ references(T.size p)(T.instruction i a) /\ rank(T.instruction i a)<=6.
Proof.
 pose proof(in_bounds _ _ _ hit);pose proof(size_pos a);destruct a;cbn [T.instruction references rank T.size GraphRank.rank] in *;
 try destruct n;try pose proof(size_pos a1);try pose proof(size_pos a2);try pose proof(size_pos a);intuition lia.
Qed.
Lemma clauses_small {n}(G:Ctx nat n)L p e (ok:valid G L (T.size p)e):
 forall xs i,(forall j a,nth_error xs j=Some a->nth_error(T.entries p)(i+j)=Some a) ->
 small G 8(clauses L e i xs).
Proof.
 induction xs as [|a rest ih];intros i at_index.
 - exists 2;split;[lia|eapply read_typed;[exact ok|apply size_pos]].
 - specialize(ih (S i) ltac:(intros j b present;replace(S i+j)with(i+S j)by lia;apply at_index,present)).
   pose proof(at_index 0 a eq_refl)as hit;rewrite Nat.add_0_r in hit.
   destruct(paid _ _ _ hit)as [fit [refs cost]].
   cbn [clauses];eapply small_arrow with(a:=7)(b:=8);[eapply quantified_small;eassumption| |lia|lia].
   eapply small_arrow with(a:=7)(b:=8);[eapply quantified_small;eassumption|exact ih|lia|lia].
Qed.
Fixpoint allocate {n} more used L p (e:frame n):Term nat n:=match more with
 | 0=>clauses L e 0 (T.entries p)
 | S j=>Π(predicate L)(allocate j (S used) L p (declare e used)) end.
Lemma allocated_small more:forall used L p n(G:Ctx nat n)e,
 used+more=T.size p -> valid G L used e -> small G 8(allocate more used L p e).
Proof.
 induction more;intros used L p n G e count ok.
 - rewrite Nat.add_0_r in count;subst;apply (clauses_small G L p e ok);auto.
 - destruct(IHmore (S used) L p _ _ _ ltac:(lia)(declare_valid _ _ _ _ ok))as[r [fit body]].
   exists(Nat.max (S(level L))r);split;[unfold level;destruct L;lia|apply tPi;[apply predicate_formed|exact body]].
Qed.

Definition formula {n} L p (pow:Term nat n)(env:nat->Term nat n):Term nat n:=
 allocate(T.size p) 0 L p (Frame pow (fun _=>lift_closed Domain) env).
Theorem formed {n}(G:Ctx nat n)L p pow env (pw:Typed G pow GraphRank.endo)
 (vals:forall i,Typed G(env i)(lift_closed Domain)):small G 8(formula L p pow env).
Proof. apply allocated_small;[reflexivity|repeat split;auto;intros;lia]. Qed.
Definition padded {n} L p pow env : Term nat n := Arrow(lift_closed EquationalGraph.padding)(formula L p pow env).
Theorem exact_rank {n}(G:Ctx nat n)L p pow env (pw:Typed G pow GraphRank.endo)
 (vals:forall i,Typed G(env i)(lift_closed Domain)):Typed G(padded L p pow env)(𝓤 9).
Proof.
 destruct(formed G L p pow env pw vals)as[r [fit body]].
 replace 9 with (Nat.max(S 8)r) by lia;apply arrow_formation;[exact(lift_closed_typed G _ _ EquationalGraph.padding_formed)|exact body].
Qed.

Definition bound_env {n}(a b:Term nat n)i:=match i with 0=>a|1=>b|_=>lift_closed Codes.zero end.
Definition graph {n} L p (pow:Term nat n) :Term nat n :=
 lam(lift_closed Domain)(lam(lift_closed Domain)(padded L p (shift(shift pow))(bound_env (var(fsucc fzero)) V0))).
Theorem graph_typed {n}(G:Ctx nat n)L p pow (pw:Typed G pow GraphRank.endo):
 Typed G(graph L p pow)(lift_closed TowerMotive.graph_type).
Proof.
 unfold graph,TowerMotive.graph_type;unfold lift_closed at 3;rewrite !rename_arrow.
 unfold Arrow at 1;refine(tLam (FunctionalFormulaLogic.domain_in_context G) _).
 change(Typed (G&lift_closed Domain) (lam(lift_closed Domain)(padded L p (shift(shift pow))(bound_env (var(fsucc fzero)) V0)))
        (Arrow(lift_closed Domain)(𝓤 9))).
 unfold Arrow;refine(tLam (FunctionalFormulaLogic.domain_in_context _) _).
 apply exact_rank;[repeat apply shift_power;assumption|].
 intros [|[|i]];cbn [bound_env].
 - rewrite !lift_closed_shift;exact(tV ((G&lift_closed Domain)&lift_closed Domain)(fsucc fzero)).
 - rewrite lift_closed_shift;exact(tV ((G&lift_closed Domain)&lift_closed Domain)fzero).
 - apply lift_closed_typed,Foundations.zero_typed.
Qed.
Print Assumptions exact_rank.
Print Assumptions graph_typed.
