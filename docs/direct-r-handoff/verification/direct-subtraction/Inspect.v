From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Graph Run Machine.
From DirectAlgebra Require Import Algebra.
From DirectBinder Require Import Shape.
From DirectSymbolic Require Import Agreement.
From DirectSubtraction Require Import Step Folds Fusion Lockstep Ground Threshold Observe Refute Macro Joined.
Import Core CommonCodes Structural ListNotations.
Infix "∙" := app (at level 29, left associativity).
Definition strip := Loop Id (Then (Then Tail Head) Tail).
Definition ct f e y := Lockstep.relation ∙ Algebra.quote f ∙ Algebra.quote e ∙ Algebra.quote y.
Definition same_machine f e : Lockstep.drop f e = run strip(Machine.fork f e) := Lockstep.original f e.
Definition introduce f e : {u:closed_term|Typed ε u(ct f e(run strip(Machine.fork f e)))} := Ground.original f e.
Definition reject f e y : Agreement.bit y <> Agreement.bit(run strip(Machine.fork f e)) ->
 Typed ε (Refute.program (Agreement.bit y) f e y)(Arrow(ct f e y)Bottom) := Refute.wrong_root f e y.
Definition signed_step b : Typed ε (Step.reject b)(Step.target b) := Step.rejects_change b.
Definition all_positions : Typed ε Folds.to_addresses Folds.addresses_type := Folds.all_addresses.
Definition counter_test n k t (u:Term nat n) : k<count t ->
 @Counter.use n Threshold.observe k ∙ Observe.iterated k t u =ᵝ lift_closed Top := Observe.many k t u.
Definition attach t : {u:closed_term|Typed ε u(app Fusion.family(Algebra.quote t))} := Fusion.provide t.
Definition macro_clause x y t : {u:closed_term|Typed ε u(Macro.formula ∙ Algebra.quote(code y) ∙ Algebra.quote(code x)
 ∙ Algebra.quote t ∙ Algebra.quote(run(Then (Both y x) strip)t))} := Macro.provide x y t.
Definition witness_shape (flag:bool) i := if flag then
 napps(NClosed Algebra.fork_term)[NVar i;NVar(S i)] else NClosed Algebra.empty.
Definition input_macro b := napps(NClosed Macro.formula)[NClosed(Algebra.quote(code Machine.Nil));
 NClosed(Algebra.quote(code Id));witness_shape b 0;witness_shape(negb b)2].
Definition at_parent b : Typed ε (Joined.reject b)
 (close(npis([(0,Algebra.C);(1,Algebra.C);(2,Algebra.C);(3,Algebra.C);(100,input_macro b)])(NClosed Bottom))
 (ltac:(destruct b;reflexivity))) := Joined.changed b.
Definition both_models : Typed ε Macro.build Macro.signature := Macro.typed.
Print Assumptions same_machine.
Print Assumptions introduce.
Print Assumptions reject.
Print Assumptions signed_step.
Print Assumptions all_positions.
Print Assumptions counter_test.
Print Assumptions attach.
Print Assumptions macro_clause.
Print Assumptions at_parent.
Print Assumptions both_models.
