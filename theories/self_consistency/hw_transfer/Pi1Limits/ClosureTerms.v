(** The actual tower graph passed to the rank-ten motive. Its only
    arithmetic constructors are zero, successor and addition. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFunctionalTerms DirectRFunctionalFormulaLogic.
From Pi1Stages Require GraphRank EquationalGraph TowerMotive.
From Pi1Limits Require ClosureLanguage TruthTyping.
Import DirectRKernel.Core DirectRStructural.Structural DirectRCodes.Codes NegativeLogic.
Module C:=ClosureLanguage.
Unset Implicit Arguments.

Fixpoint expression {n}(v:nat->Term nat n)t := match t with
 | C.name i=>v i | C.zero=>lift_closed Codes.zero
 | C.next u=>app(lift_closed Codes.successor)(expression v u)
 | C.sum a b=>app(app(lift_closed Codes.addition)(expression v a))(expression v b) end.
Definition raised {n}(v:nat->Term nat n):nat->Term nat(S n):=fun i=>shift(v i).
Fixpoint code {n}(v r:nat->Term nat n)p :=match p with
 | C.test i a b=>app (app(r i)(expression v a))(expression v b)
 | C.arrow a b=>Arrow(code v r a)(code v r b)
 | C.number a=>Π(lift_closed Domain)(code (C.push V0(raised v))(raised r)a)
 | C.relation a=>Π(TruthTyping.predicate 2)(code(raised v)(C.push V0(raised r))a) end.
Fixpoint rank p := match p with
 | C.test _ _ _=>2 | C.arrow a b=>Nat.max(S(rank a))(rank b)
 | C.number a=>Nat.max 4(rank a) | C.relation a=>Nat.max 5(rank a) end.
Fixpoint scope count p :Prop:=match p with
 | C.test i _ _=>i<count | C.arrow a b=>scope count a /\ scope count b
 | C.number a=>scope count a | C.relation a=>scope(S count)a end.
Lemma term_typed {n}(G:Ctx nat n) v t (ok:forall i,Typed G(v i)(lift_closed Domain)):
 Typed G(expression v t)(lift_closed Domain).
Proof.
 induction t;cbn [expression];[apply ok|apply lift_closed_typed,Foundations.zero_typed| |].
 - apply arrow_application with(A:=lift_closed Domain);[|assumption].
   exact(lift_closed_typed G _ _ Foundations.successor_typed).
 - now apply FunctionalTerms.binary_typed;auto using Foundations.addition_typed.
Qed.
Lemma typed p:forall count n(G:Ctx nat n)v r,scope count p ->
 (forall i,Typed G(v i)(lift_closed Domain)) ->
 (forall i,i<count -> Typed G(r i)(TruthTyping.predicate 2)) ->
 Typed G(code v r p)(𝓤(rank p)).
Proof.
 induction p;intros count n' G v r sc nv nr;cbn [code rank scope] in *.
 - apply arrow_application with(A:=lift_closed Domain);[|apply term_typed,nv].
   apply arrow_application with(A:=lift_closed Domain);[apply nr,sc|apply term_typed,nv].
 - apply arrow_formation;[apply (IHp1 count)|apply (IHp2 count)];tauto.
 - apply tPi;[apply FunctionalFormulaLogic.domain_in_context|]. eapply IHp;[exact sc| |].
   + intros [|i];unfold C.push,raised;rewrite lift_closed_shift;
     [exact(tV (G&lift_closed Domain) fzero)|apply weakening,nv].
   + intros i fit;unfold raised;rewrite <-(TruthTyping.predicate_shift 2);apply weakening,nr,fit.
 - change(Typed G (Π(TruthTyping.predicate 2)(code(raised v)(C.push V0(raised r))p))
          (𝓤(Nat.max(S(TruthTyping.level 2))(rank p)))).
   apply tPi;[apply TruthTyping.predicate_formed|]. eapply IHp;[exact sc| |].
   + intro i;unfold raised;rewrite lift_closed_shift;apply weakening,nv.
   + intros [|i] fit;unfold C.push,raised;rewrite <-(TruthTyping.predicate_shift 2);
     [exact(tV (G&TruthTyping.predicate 2)fzero)|apply weakening,nr;lia].
Qed.
Definition source := C.tower(C.name 0)(C.name 1).
Definition env:nat->Term nat 2:=fun i=>match i with
 | 0=>var(fsucc fzero) | 1=>V0 | _=>lift_closed Codes.zero end.
Definition graph:Term nat 0 := lam Domain(lam(lift_closed Domain)
 (Arrow(lift_closed EquationalGraph.padding)(code env (fun _=>lift_closed Domain)source))).
Lemma raw_rank : rank source=7.
Proof. reflexivity. Qed.
Theorem graph_typed : Typed ε graph TowerMotive.graph_type.
Proof.
 unfold graph,TowerMotive.graph_type,Arrow at 1.
 refine(tLam (FunctionalFormulaLogic.domain_in_context ε) _).
 refine(tLam (FunctionalFormulaLogic.domain_in_context _) _).
 apply arrow_formation with(a:=8)(b:=7);[exact(lift_closed_typed _ _ _ EquationalGraph.padding_formed)|].
 rewrite <-raw_rank. apply (typed source 0).
 - cbv;lia.
 - intros [|[|i]];cbn [env];
   [rewrite !lift_closed_shift;exact(tV ((ε&Domain)&lift_closed Domain)(fsucc fzero))|
    rewrite lift_closed_shift;exact(tV ((ε&Domain)&lift_closed Domain)fzero)|
    apply lift_closed_typed,Foundations.zero_typed].
 - intros;lia.
Qed.
Print Assumptions raw_rank.
Print Assumptions graph_typed.
