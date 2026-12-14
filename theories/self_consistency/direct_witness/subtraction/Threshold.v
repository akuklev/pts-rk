(** The fuel determines the length of a shift register. Every register
    has rank two. Its operation returns x, y, or the successor of x.
    Packing the three cases into one operation lets a single structural
    recursion carry both the selector and the transition. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine Retained.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
From DirectSymbolic Require Import Window.
From DirectSubtraction Require Import Balance Lockstep.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition B := NClosed(@selector_type 2 0).
Definition yes := NClosed(point 2 0).
Definition no := NClosed(point 2 1).
Definition register f := napps f[NSort 2;nArrow B(NSort 1);
 nlams[(31,NSort 2);(32,NSort 2)](nArrow B(v 32))].
Definition args := Window.tree_args.
Definition origin := close(nlams args(Window.recursor register
 (NLam 49 B(NClosed Bottom))(NLam 49 B(Window.force(v 83)))(v 1)))eq_refl.
Definition read_type f := nArrow(register f)(NSort 1).
Definition observe := close(nlams args(Window.recursor read_type
 (NLam 46 (register(NClosed Run.empty))(NApp(v 46)yes))
 (NLam 46 (register(Run.nodeN(v 80)(v 81)))(NApp(Window.force(v 83))(NApp(v 46)no))) (v 1)))eq_refl.
Definition interface f := nArrow B(nArrow B(nArrow(register f)(nArrow(register f)(register f)))).
Definition params f := [(44,B);(45,B);(46,register f);(47,register f);(49,B)].
Definition base_op := nlams (params(NClosed Run.empty))
 (napps(v 44)[NApp(v 46)(v 49);napps(v 45)[NApp(v 47)(v 49);NClosed Top]]).
Definition choose old d x y := napps old[d;yes;x;y].
Definition tick old x := napps old[no;no;x;x].
Definition next_op :=
 let old:=Window.force(v 83) in let first:=NApp(v 46)yes in
 nlams(params(Run.nodeN(v 80)(v 81)))
 (choose old(v 44)(NApp(v 46)(v 49))
  (choose old(v 45)(NApp(v 47)(v 49))
   (choose old(v 49)(tick old first)first))).
Definition operation := close(nlams args(Window.recursor interface base_op next_op(v 1)))eq_refl.
Definition origin_type := close(npis args(register(v 0)))eq_refl.
Definition observe_type := close(npis args(read_type(v 0)))eq_refl.
Definition operation_type := close(npis args(interface(v 0)))eq_refl.
Lemma origin_typed : Typed ε origin origin_type. Proof. Retained.check_term. Qed.
Lemma observe_typed : Typed ε observe observe_type. Proof. Retained.check_term. Qed.
Lemma operation_typed : Typed ε operation operation_type. Proof. Retained.check_term. Qed.
Definition instance f g :=
 let args:=[f;g] in let op:=napps(NClosed operation)args in
 [register f;napps(NClosed origin)args;NLam 46 (register f)(tick op(v 46));napps(NClosed observe)args].
Definition fields := Window.tree_args++Balance.input.
Definition read positive := close(nlams fields
 (napps(NClosed(Balance.read positive))(map v[70;71;72;55]++[NClosed Algebra.empty]++instance(v 0)(v 1))))eq_refl.
Definition rest positive := skipn 5(Balance.params positive(v 70)(v 71)(v 72)).
Definition signature positive := close(npis fields
 (napps(nlams Balance.counter(npis(rest positive)(NClosed Bottom)))(instance(v 0)(v 1))))
 (ltac:(destruct positive;reflexivity)).
Theorem detected positive : Typed ε (read positive)(signature positive).
Proof. destruct positive;Retained.check_term. Qed.
Print Assumptions origin_typed.
Print Assumptions observe_typed.
Print Assumptions operation_typed.
Print Assumptions detected.
