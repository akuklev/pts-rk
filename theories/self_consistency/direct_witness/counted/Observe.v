(** Inspect either evaluation in the complete checker telescope. A client
    sees the selected bound, value, both generators, the proof of the
    selected sign and the recursively observed child. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import DefEq Context.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Graph Run Machine Retained.
From DirectBinder Require Import Shape.
From DirectAlgebra Require Import Algebra.
From DirectBinary Require Import Classifier.
From DirectPremise Require Import Hybrid.
From DirectCounted Require Import Gate Trace Checker.
Import Core CommonCodes ListNotations.
Local Abbreviation v := NVar.
Definition delayed := nArrow Algebra.C Algebra.C.
Definition force z := NApp z (NClosed Algebra.empty).
Definition node l r := napps(NClosed Algebra.fork_term)[l;r].
Definition pack := fold_right node (NClosed Algebra.empty).
Definition guard ok := Trace.ok_at ok(napps(NClosed Gate.term)(map v [0;1;2;3])).
Definition handler ok := npis(Gate.data++[(4,guard ok);(5,Algebra.C)]) Algebra.C.
Definition clients := [(130,handler true);(131,handler false)].
Definition ordinary r := nlams (Run.data_args r++map(fun i=>(i,delayed))(Run.hypotheses r)++[(90,Algebra.C)])
 (pack(map(fun i=>force(v i))(Run.hypotheses r))).
Definition selected paired ok child := napps(v(if ok:bool then 130 else 131))
 [Run.pattern(Trace.bound paired)v;v 14;v 3;v 15;v 16;child].
Definition counted paired ok := nlams (Retained.fields(Trace.names paired)++Trace.generators paired++
 Trace.guards paired ok++[(17,delayed);(90,Algebra.C)]) (selected paired ok(force(v 17))).
Definition fold h := force(napps h(NLam 99 Run.C delayed::map ordinary ops++
 [counted true true;counted true false;counted false true;counted false false])).
Definition source_row q := NApp(NClosed Trace.family)q.
Definition worker := close(nlams([(70,Run.C);(71,source_row(v 70))]++clients)(fold(v 71)))eq_refl.
Definition signature := close(npis([(70,Run.C);(71,source_row(v 70))]++clients)Algebra.C)eq_refl.
Theorem typed : Typed ε worker signature. Proof. Retained.check_term. Qed.

Definition local_args paired ok := Retained.fields(Trace.names paired)++Trace.generators paired++
 Trace.guards paired ok++[(17,Trace.premise(Trace.sub paired))]++clients.
Definition built paired ok := nlams Trace.cases(napps(v(Trace.tag paired ok))
 (map v(Trace.names paired)++map v [14;15;16]++[napps(v 17)Trace.arguments])).
Definition read_case paired ok := close(nlams(local_args paired ok)(fold(built paired ok)))
 (ltac:(destruct paired,ok;reflexivity)).
Definition result_case paired ok := close(nlams(local_args paired ok)(selected paired ok(fold(v 17))))
 (ltac:(destruct paired,ok;reflexivity)).
Theorem delivers paired ok : read_case paired ok =ᵝ result_case paired ok.
Proof. destruct paired,ok;apply(HeadConversionCheck.compare_sound 1024);vm_compute;reflexivity. Qed.

Definition fields := Hybrid.cells(Hybrid.static++Hybrid.ports)++Checker.conditions++clients.
Definition both := close(nlams fields(node(fold(v 69))(fold(v 70))))eq_refl.
Definition result := close(npis fields Algebra.C)eq_refl.
Theorem at_checker : Typed ε both result. Proof. Retained.check_term. Qed.
Print Assumptions typed.
Print Assumptions delivers.
Print Assumptions at_checker.
