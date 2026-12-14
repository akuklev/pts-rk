(** Original PTS terms for the two directions of each defining clause.
    All relation variables take the same number of numeric arguments and
    return a type of rank two. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations
 DirectRFunctionalFormulaLogic DirectRFunctionalBounded.
From Pi1Stages Require GraphRank EquationalGraph TowerMotive.
From Pi1Limits Require TruthTable.
Import DirectRKernel.Core DirectRStructural.Structural DirectRCodes.Codes NegativeLogic ListNotations.
Module H:=Hw.Syntax.
Module T:=TruthTable.
Unset Implicit Arguments.

Fixpoint predicate {n} L:Term nat n := match L with
 | 0=>𝓤 2 | S l=>Arrow(lift_closed Domain)(predicate l) end.
Lemma predicate_shift {n} L:shift(@predicate n L)=predicate L.
Proof. induction L;[reflexivity|cbn [predicate];now rewrite shift_arrow,IHL,<-lift_closed_shift]. Qed.
Definition level L:=match L with 0=>0 | S _=>4 end.
Lemma predicate_formed {n}(G:Ctx nat n)L:Typed G(predicate L)(𝓤(level L)).
Proof.
 induction L;[exact(tU G 2)|]. assert(eq:level(S L)=Nat.max 4(level L))by(destruct L;reflexivity).
 rewrite eq;apply arrow_formation;[apply FunctionalFormulaLogic.domain_in_context|exact IHL].
Qed.
Record frame n:=Frame { power:Term nat n; tables:nat->Term nat n; values:nat->Term nat n }.
Arguments Frame {n}. Arguments power {n}. Arguments tables {n}. Arguments values {n}.
Definition valid {n}(G:Ctx nat n) L count (e:frame n) :=
 Typed G(power e)GraphRank.endo /\
 (forall i,i<count->Typed G(tables e i)(predicate L)) /\
 (forall i,Typed G(values e i)(lift_closed Domain)).
Definition number {n}(e:frame n) := Frame (shift(power e))(fun i=>shift(tables e i))(GraphRank.under(values e)).
Definition declare {n}(e:frame n) count := Frame (shift(power e))
 (fun i=>if i=?count then V0 else shift(tables e i))(fun i=>shift(values e i)).
Lemma shift_power {n}(G:Ctx nat n) A t (typed:Typed G t GraphRank.endo):
 Typed(G&A)(shift t)GraphRank.endo.
Proof. unfold GraphRank.endo in *;rewrite !lift_closed_shift,<-shift_arrow;apply weakening,typed. Qed.
Lemma number_valid {n}(G:Ctx nat n)L count e (ok:valid G L count e):
 valid(G&lift_closed Domain)L count(number e).
Proof.
 destruct ok as [pw [ts vs]];split;[apply shift_power,pw|];split.
 - intros i fit;cbn;rewrite <-(predicate_shift L);apply weakening,ts,fit.
 - intros [|i];cbn [values number GraphRank.under];rewrite lift_closed_shift;[exact(tV (G&lift_closed Domain) fzero)|apply weakening,vs].
Qed.
Lemma declare_valid {n}(G:Ctx nat n)L count e (ok:valid G L count e):
 valid(G&predicate L)L(S count)(declare e count).
Proof.
 destruct ok as [pw [ts vs]];split;[apply shift_power,pw|];split.
 - intros i fit;cbn;rewrite <-(predicate_shift L);destruct(Nat.eqb_spec i count);
   [exact(tV (G&predicate L) fzero)|apply weakening,ts;lia].
 - intros i;cbn [values declare];rewrite lift_closed_shift;apply weakening,vs.
Qed.

Fixpoint apply_values {n} L (r:Term nat n)(v:nat->Term nat n) := match L with
 | 0=>r | S l=>apply_values l (app r (v 0))(fun i=>v(S i)) end.
Lemma apply_typed {n}(G:Ctx nat n) L : forall r v,
 Typed G r(predicate L) -> (forall i,Typed G(v i)(lift_closed Domain)) ->
 Typed G(apply_values L r v)(𝓤 2).
Proof. induction L;intros r v hr hv;[exact hr|apply IHL;[apply arrow_application with(A:=lift_closed Domain);auto|auto]]. Qed.
Definition read {n} L(e:frame n)i:=apply_values L(tables e i)(values e).
Lemma read_typed {n}(G:Ctx nat n)L count e i (ok:valid G L count e)(fit:i<count):
 Typed G(read L e i)(𝓤 2).
Proof. destruct ok as [_ [r v]];apply apply_typed;auto. Qed.
Definition local {n} L(e:frame n)(c:T.clause) := match c with
 | T.atom a=>GraphRank.code(power e)(values e)a
 | T.implies i j=>Arrow(read L e i)(read L e j)
 | T.denies i=>Neg(read L e i)
 | T.every i=>Π(lift_closed Domain)(read L(number e)i) end.
Definition rank c :=match c with
 | T.atom a=>GraphRank.rank a | T.implies _ _ | T.denies _=>3 | T.every _=>4 end.
Definition references count c:=match c with
 | T.atom _=>True | T.implies i j=>i<count /\ j<count
 | T.denies i | T.every i=>i<count end.
Lemma local_typed {n}(G:Ctx nat n)L count e c (ok:valid G L count e)(refs:references count c):
 Typed G(local L e c)(𝓤(rank c)).
Proof.
 destruct c;cbn [local rank references] in *.
 - apply GraphRank.typed;apply ok.
 - apply arrow_formation with(a:=2)(b:=2);apply(read_typed G L count);tauto.
 - apply neg_formation,(read_typed G L count);tauto.
 - change (Typed G (Π(lift_closed Domain)(read L(number e)i))(𝓤(Nat.max (S 3) 2)));apply tPi;[apply FunctionalFormulaLogic.domain_in_context|apply(read_typed _ L count);auto using number_valid].
Qed.

Definition small {n}(G:Ctx nat n) k A :=exists r,r<=k /\ Typed G A(𝓤 r).
Lemma small_arrow {n}(G:Ctx nat n) A B a b k (l:small G a A)(r:small G b B)
 (left:S a<=k)(right:b<=k):small G k (Arrow A B).
Proof. destruct l as [i [? hi]],r as [j [? hj]];exists(Nat.max (S i) j);split;[lia|now apply arrow_formation]. Qed.
Definition direction {n} L(e:frame n) i c (side:bool) :=
 let a:=read L e i in let b:=local L e c in if side then Arrow a b else Arrow b a.
Lemma step_small {n}(G:Ctx nat n)L count e i c side (ok:valid G L count e)(fit:i<count)
 (refs:references count c)(cost:rank c<=6):small G 7 (direction L e i c side).
Proof.
 assert(a:small G 2(read L e i))by(exists 2;split;[lia|eapply read_typed;eassumption]).
 assert(b:small G 6(local L e c))by(exists(rank c);split;[assumption|eapply local_typed;eassumption]).
 destruct side;unfold direction;eapply small_arrow;eauto;lia.
Qed.
Fixpoint quantify {n} k L(e:frame n)i c side := match k with
 | 0=>direction L e i c side
 | S j=>Π(lift_closed Domain)(quantify j L(number e)i c side) end.
Lemma quantified_small k :forall n (G:Ctx nat n)L count e i c side,
 valid G L count e -> i<count -> references count c -> rank c<=6 ->
 small G 7(quantify k L e i c side).
Proof.
 induction k;intros n G L count e i c side ok fit refs cost;[eapply step_small;eassumption|].
 destruct(IHk _ _ _ _ _ _ _ side (number_valid _ _ _ _ ok) fit refs cost)as[r [fee body]].
 exists(Nat.max 4 r);split;[lia|apply tPi;[apply FunctionalFormulaLogic.domain_in_context|exact body]].
Qed.
Print Assumptions quantified_small.
