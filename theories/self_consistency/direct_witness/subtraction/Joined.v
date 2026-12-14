(** Minus Id Nil strips zero steps from a completely arbitrary operand.
    The two ordinary evaluation proofs expose facts at the hidden fuel
    and operand. The lockstep proof uses both of them to refute the
    opposite reported bit. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Graph Machine Retained.
From DirectAlgebra Require Import Algebra.
From DirectSubtraction Require Import Lockstep Macro Operand.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition prog p := NClosed(Algebra.quote(code p)).
Definition shape (b:bool) i := if b then Lockstep.node(v i)(v(S i)) else Lockstep.zero.
Definition input b := shape b 0.
Definition output b := shape(negb b)2.
Definition original p x y := NApp(Paths.motive Operand.ps Operand.cs)(interpreted(Macro.j(prog p)x y)).
Definition registers b := [(104,Algebra.C);(105,Algebra.C)]++Macro.certificates++[
 (190,original Machine.Nil(input b)(v 104));(191,original Id(input b)(v 105));
 (192,needed b(v 104)(v 105)(output b));(90,Algebra.C)].
Definition consumer b :=
 let fuel_empty:=napps(NClosed no_nil)[interpreted(input b);interpreted(v 104);v 190] in
 let operand:=NLam 37 (signed(negb b)(v 105))(napps(NClosed(copy b))
    [interpreted(input b);interpreted(v 105);v 191;Operand.proof b;v 37]) in
 nlams(registers b)(napps(v 192)[NClosed Algebra.empty;fuel_empty;Operand.proof(negb b);operand]).
Definition envelope b := Lockstep.data [0;1;2;3]++[(100,napps(NClosed Macro.formula)
 [prog Machine.Nil;prog Id;input b;output b])].
Definition reject b := close(nlams(envelope b)
 (napps(v 100)(Operand.ordinary++[NClosed(motive b)]++map(fun c=>NClosed(rule b c))clauses++
 [nArrow Algebra.C(NClosed Bottom);consumer b;NClosed Algebra.empty])))
 (ltac:(destruct b;vm_compute;reflexivity)).
Definition result b := close(npis(envelope b)(NClosed Bottom))(ltac:(destruct b;reflexivity)).
Theorem changed b : Typed ε (reject b)(result b).
Proof. destruct b;Retained.check_term. Qed.
Print Assumptions changed.
