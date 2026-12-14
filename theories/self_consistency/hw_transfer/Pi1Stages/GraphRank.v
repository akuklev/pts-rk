(** Rank of the literal logical expansion of the Hw tower graph. Powers of
    two are supplied as a domain endomorphism, so their implementation cannot
    account for the measured rank. Number quantifiers are unrestricted. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk Require Import Inversions Preservation DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations
 DirectRFunctionalTerms DirectRFunctionalBounded DirectRFunctionalFormulaLogic.
From Hw Require Syntax SuperexponentialCut.
Import DirectRKernel.Core DirectRStructural.Structural DirectRCodes.Codes NegativeLogic.
Module H := Hw.Syntax.
Unset Implicit Arguments.

Fixpoint expression {n} (pow:Term nat n)(env:nat->Term nat n)(t:H.term) : Term nat n :=
 match t with
 | H.Var i => env i
 | H.Fn0 _ => lift_closed Codes.zero
 | H.Fn1 f x => app (if Nat.eqb f 0 then lift_closed Codes.successor else pow) (expression pow env x)
 | H.Fn2 f x y => app (app (if Nat.eqb f 0 then lift_closed Codes.addition else lift_closed Codes.multiplication)
       (expression pow env x)) (expression pow env y)
 end.
Definition under {n}(env:nat->Term nat n)(i:nat) : Term nat (S n) :=
 match i with 0=>V0|S j=>shift(env j) end.
Fixpoint code {n}(pow:Term nat n)(env:nat->Term nat n)(p:H.formula) : Term nat n :=
 match p with
 | H.Eq t s=>EqAt(expression pow env t)(expression pow env s)
 | H.Rel2 0 t s=>LeAt(expression pow env t)(expression pow env s)
 | H.Imp a b=>Arrow(code pow env a)(code pow env b)
 | H.Not a=>Neg(code pow env a)
 | H.All a=>Π(lift_closed Domain)(code (shift pow)(under env)a)
 | _=>lift_closed Bottom
 end.
Fixpoint rank p := match p with
 | H.Eq _ _|H.Rel2 0 _ _=>6
 | H.Imp a b=>Nat.max (S(rank a))(rank b)
 | H.Not a=>S(rank a)
 | H.All a=>Nat.max 4(rank a)
 | _=>1 end.

Definition endo {n} := Arrow (@lift_closed n Domain) (lift_closed Domain).
Lemma expressions {n} (G:Ctx nat n) pow env t (power:Typed G pow endo)
 (names:forall i,Typed G (env i)(lift_closed Domain)):
 Typed G (expression pow env t)(lift_closed Domain).
Proof.
 induction t; cbn [expression].
 - apply names.
 - exact(lift_closed_typed G _ _ Foundations.zero_typed).
 - destruct(n0 =? 0) eqn:E;apply arrow_application with (A:=lift_closed Domain);auto.
   exact(lift_closed_typed G _ _ Foundations.successor_typed).
 - destruct(n0 =? 0) eqn:E;apply FunctionalTerms.binary_typed;auto using Foundations.addition_typed,Foundations.multiplication_typed.
Qed.

Theorem typed p : forall n (G:Ctx nat n) pow env, Typed G pow endo ->
 (forall i,Typed G(env i)(lift_closed Domain))->Typed G(code pow env p)(𝓤(rank p)).
Proof.
 induction p;intros n' G pow env power names;cbn [code rank].
 - apply FunctionalBounded.equality_formation;apply expressions;assumption.
 - apply bottom_in_context.
 - destruct n;[apply FunctionalBounded.order_formation;apply expressions;assumption|apply bottom_in_context].
 - apply bottom_in_context.
 - apply arrow_formation;auto.
 - apply neg_formation;auto.
 - apply tPi;[apply FunctionalFormulaLogic.domain_in_context|]. apply IHp.
   + unfold endo in *. rewrite !lift_closed_shift,<-shift_arrow.
     apply weakening;exact power.
   + intros [|i];unfold under;rewrite lift_closed_shift;[exact(tV (G & lift_closed Domain) fzero)|apply weakening,names].
Qed.

Definition tower := SuperexponentialCut.bounded_tower_formula (H.Var 0)(H.Var 1).
Eval vm_compute in (rank tower).

Theorem exceeds_graph_rank {n} (G:Ctx nat n) pow env (power:Typed G pow endo)
 (names:forall i, Typed G (env i)(lift_closed Domain)):
 ~Typed G(code pow env tower)(𝓤 9).
Proof.
 intro small; assert (equal:rank tower=9).
 { apply (@equiv_𝓤_inversion nat n). eapply uniqueness_of_typing; [exact (typed tower n G pow env power names)|exact small]. }
 vm_compute in equal;discriminate.
Qed.

Print Assumptions typed.
Print Assumptions exceeds_graph_rank.
