(** Observations shared by the two operand programs and the lockstep
    comparison. Nil is empty and identity preserves either root bit. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Graph Machine Retained.
From DirectAlgebra Require Import Algebra Midpoint.
From DirectLoops Require Import Paths Search Emit Accumulator.
From DirectSubtraction Require Import Lockstep.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition cs := Accumulator.same_bit Id [] [] ++ [Accumulator.shape Machine.Nil [false]++[(Midpoint.output,true)]].
Definition ps := paths cs.
Definition chosen := coords ps cs.
Definition method r := close(Emit.law ps cs r)(ltac:(destruct r;vm_compute;reflexivity)).
Lemma all_methods r : Typed ε (method r)(close(Emit.law_type ps cs r)(ltac:(destruct r;vm_compute;reflexivity))).
Proof. destruct r;Retained.check_term. Qed.
Definition interpreted x := napps x(firstn 3 chosen).
Definition bit x := probe ps(interpreted x)[].
Definition signed (b:bool) x := if b then bit x else neg(bit x).
Definition proof (b:bool) := if b then NClosed top_proof else Paths.identity_bottom.
Definition ordinary := chosen++map(fun r=>NClosed(method r))ops.
Definition j p := Graph.goal(lit(code p))(Graph.arg 0)(Graph.arg 1).
Definition low p := [(0,NClosed(carrier ps));(1,NClosed(carrier ps));(2,packet ps cs(j p))].
Definition use p i xs :=
 napps(extract_clause ps cs (j p)(v 2)i)
 (map Accumulator.want(at_pattern(j p)(Accumulator.shape p [false]))++xs++[Paths.identity_bottom]).
Definition no_nil := close(nlams(low Machine.Nil++[(3,probe ps(v 1)[])])(use Machine.Nil 2 [v 3]))eq_refl.
Lemma nil_typed : Typed ε no_nil(close(npis(low Machine.Nil)(neg(probe ps(v 1)[])))eq_refl).
Proof. Retained.check_term. Qed.
Definition low_sign (b:bool) x := if b then probe ps x [] else neg(probe ps x []).
Definition copy b := close(nlams(low Id++[(3,low_sign b(v 0));(4,low_sign(negb b)(v 1))])
 (use Id (if b then 0 else 1)[v 3;v 4]))(ltac:(destruct b;reflexivity)).
Definition copy_type b := close(npis(low Id++[(3,low_sign b(v 0));(4,low_sign(negb b)(v 1))])(NClosed Bottom))
 (ltac:(destruct b;reflexivity)).
Lemma copied b : Typed ε (copy b)(copy_type b). Proof. destruct b;Retained.check_term. Qed.
(** Given an empty fuel observation and the alleged wrong result, the
    lockstep row takes a contradiction at the operand observation. This
    continuation form also covers an arbitrary symbolic intermediate. *)
Definition needed b f e y :=
 npis[(90,Algebra.C);(91,signed false f);(92,signed(negb b)y);(93,neg(signed(negb b)e))](NClosed Bottom).
Definition motive b := close(nlams Lockstep.fields(needed b(v 70)(v 71)(v 72)))(ltac:(destruct b;reflexivity)).
Definition reason (b:bool) c := match c with
 |both_empty|fresh=>NApp(v 93)(v 92)
 |exhausted|descend=>NApp(v 91)(NClosed top_proof) end.
Definition local_binders b c := let '(f,e,y):=parent c in
 Lockstep.data(arguments c)++(match child c with Some(f1,e1,y1)=>[(20,needed b f1 e1 y1)]|None=>[]end)
 ++[(90,Algebra.C);(91,signed false f);(92,signed(negb b)y);(93,neg(signed(negb b)e))].
Definition rule b c := close(nlams(local_binders b c)(reason b c))(ltac:(destruct b,c;reflexivity)).
Lemma lock_methods b c : Typed ε (rule b c)(close(npis(local_binders b c)(NClosed Bottom))(ltac:(destruct b,c;reflexivity))).
Proof. destruct b,c;Retained.check_term. Qed.
Print Assumptions all_methods.
Print Assumptions copied.
Print Assumptions lock_methods.
