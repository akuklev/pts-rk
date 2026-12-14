(** Separate substitution of the five data arguments from conversion of
    the three tests. The negative observation binds an arbitrary initial
    register, so it remains in an open context when substituting. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Run Machine.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
From DirectSubtraction Require Import Threshold Counter Observe Lockstep.
Import Core CommonCodes Structural ListNotations.
Infix "∙" := app (at level 29, left associativity).
Definition apply5 {n} pos (a g f e y:Term nat n) := lift_closed(Threshold.read pos) ∙ a ∙ g ∙ f ∙ e ∙ y.
Definition tests {n} pos (a g f e y:Term nat n) :=
 let z:=lift_closed origin ∙ a ∙ g in
 let see:=lift_closed observe ∙ a ∙ g in
 let run:=lift_closed iter ∙ a ∙ g in
 let b:=lift_closed Bottom in let sign:=lift_closed mark ∙ y in
 let always:=Π (lift_closed reg ∙ a)
   (lift_closed observe ∙ shift a ∙ shift g ∙ (lift_closed iter ∙ shift a ∙ shift g ∙ shift e ∙ V0)) in
 if pos:bool then Arrow sign(Arrow(see ∙ (run ∙ f ∙ (run ∙ y ∙ z)))(Arrow(Arrow(see ∙ (run ∙ e ∙ z))b)b))
 else Arrow(Arrow sign b)(Arrow always(Arrow(Arrow(see ∙ (run ∙ f ∙ z))b)b)).
Definition ctx := ε & Run.cell & Shape.G V0 & lift_closed Algebra.cell & lift_closed Algebra.cell & lift_closed Algebra.cell.
Definition low := @var nat 5(fsucc(fsucc(fsucc(fsucc fzero)))).
Definition generator := @var nat 5(fsucc(fsucc(fsucc fzero))).
Definition fuel5 := @var nat 5(fsucc(fsucc fzero)).
Definition env5 := @var nat 5(fsucc fzero).
Definition output := @var nat 5 fzero.
Lemma open_consumer pos : Typed ctx (apply5 pos low generator fuel5 env5 output)
 (Arrow(at_ fuel5 env5 output)(tests pos low generator fuel5 env5 output)).
Proof. destruct pos. all: eapply(HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Definition packing k f e y (i:Fin 5) := nth(Run.number i)
 [Algebra.quote y;Algebra.quote e;Algebra.quote f;Shape.provide(num k);Run.quote(num k)] Run.empty.
Definition claim f e y := at_(Algebra.quote f)(Algebra.quote e)(Algebra.quote y).
Lemma ground pos k f e y : Typed ε (apply5 pos (fuel k)(gen k)(Algebra.quote f)(Algebra.quote e)(Algebra.quote y))
 (Arrow(claim f e y)(tests pos(fuel k)(gen k)(Algebra.quote f)(Algebra.quote e)(Algebra.quote y))).
Proof.
 pose proof(typing_replace _ _ _ (open_consumer pos) 0 ε (packing k f e y)) as T.
 specialize(T ltac:(intro i;repeat depelim i;first [apply Algebra.quote_typed|apply Run.quote_typed|
   change(Typed ε (Shape.provide(num k))(Shape.G(Run.quote(num k))));apply Shape.provided])).
 destruct pos;unfold apply5,tests,at_ in T;cbn zeta in T;
 repeat(rewrite replace_arrow in T||rewrite replace_product in T||rewrite replace_application in T||
 rewrite replace_shift in T||rewrite replace_lift_closed in T||rewrite replace_variable in T);
 unfold fuel,gen;rewrite !lift_closed_zero;exact T.
Qed.
Print Assumptions open_consumer.
Print Assumptions ground.
