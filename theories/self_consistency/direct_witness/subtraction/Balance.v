(** Two consequences of positive lockstep evaluation. On a fork output,
    iterations of the fuel starting at the output count agree with the
    operand count. On empty output, an observation true after the operand count from every initial
    state holds after the fuel count from the chosen initial state. Each consumer
    takes the alleged evaluation once, at fully symbolic indices. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Retained.
From DirectAlgebra Require Import Algebra.
From DirectSubtraction Require Import Lockstep.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Local Abbreviation neg a := (nArrow a (NClosed Bottom)).
Definition state := nArrow(NClosed Top)(NSort 1).
Definition bit y := napps y[state;NLam 91 (NClosed Top)(NClosed Bottom);
 nlams[(92,state);(93,state);(91,NClosed Top)](NClosed Top);NClosed top_proof].
Definition X := v 80.
Definition base := v 81.
Definition next t := NApp(v 82)t.
Definition steps t z := napps t[X;z;nlams[(92,X);(93,X)](next(v 93))].
Definition prop t := NApp(v 84)t.
Definition counter := [(80,NSort 2);(81,X);(82,nArrow X X);(84,nArrow X(NSort 1))].
Definition params (positive:bool) f e y :=
 [(79,Algebra.C)]++counter++
 (if positive then [(30,bit y);(31,prop(steps f(steps y base)));(32,neg(prop(steps e base)))]
 else [(30,neg(bit y));(31,NPi 87 X(prop(steps e(v 87))));(32,neg(prop(steps f base)))]).
Definition result pos f e y := npis(params pos f e y)(NClosed Bottom).
Definition motive pos := close(nlams fields(result pos(v 70)(v 71)(v 72)))(ltac:(destruct pos;reflexivity)).
Lemma fits pos : Typed ε (motive pos)(close pred_type eq_refl).
Proof. destruct pos;Retained.check_term. Qed.
Definition inherited pos c := match child c with Some(f,e,y)=>[(20,result pos f e y)]|None=>[]end.
Definition successor_observation := NLam 87 X(prop(next(v 87))).
Definition recur := napps(v 20)(map v [79;80;81;82]++[successor_observation]++map v[30;31;32]).
Definition reason pos c := match c,pos with
 |both_empty,true|exhausted,true=>v 30
 |fresh,false=>NApp(v 30)(NClosed top_proof)
 |fresh,true=>NApp(v 32)(v 31)
 |both_empty,false=>NApp(v 32)(NApp(v 31)base)
 |exhausted,false=>NApp(v 32)(NApp(v 31)(next(steps(v 3)base)))
 |descend,_=>recur end.
Definition bind_result pos c := let '(f,e,y):=parent c in params pos f e y.
Definition law pos c :=
 close(nlams(data(arguments c)++inherited pos c++bind_result pos c)(reason pos c))
 (ltac:(destruct pos,c;reflexivity)).
Definition law_type pos c :=
 close(npis(data(arguments c)++inherited pos c++bind_result pos c)(NClosed Bottom))
 (ltac:(destruct pos,c;reflexivity)).
Lemma methods pos c : Typed ε (law pos c)(law_type pos c).
Proof. destruct pos,c;Retained.check_term. Qed.
Definition input := fields++[(55,cert(v 70,v 71,v 72))].
Definition read pos := close(nlams input(napps(v 55)(NClosed(motive pos)::map(fun c=>NClosed(law pos c))clauses)))eq_refl.
Definition signature pos := close(npis input(result pos(v 70)(v 71)(v 72)))(ltac:(destruct pos;reflexivity)).
Theorem from_evaluation pos : Typed ε (read pos)(signature pos).
Proof. destruct pos;Retained.check_term. Qed.
Print Assumptions fits.
Print Assumptions methods.
Print Assumptions from_evaluation.
