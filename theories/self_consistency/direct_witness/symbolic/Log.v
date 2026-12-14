(** Reify a history into a tree that can be inspected with a runtime
    address. The record uses the same tags and field order as Trace.read. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Graph Retained.
From DirectBinder Require Import Shape.
From DirectPremise Require Import History Visit.
From DirectWord Require Import Trace.
From DirectAlgebra Require Import Algebra Raise.
From DirectSymbolic Require Import Address Window.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Definition node x y := napps(NClosed Algebra.fork_term)[x;y].
Definition sequence := fold_right node (NClosed Algebra.empty).
Definition record r fields children :=
 node (NClosed(Algebra.quote(num(Trace.case_id r)))) (node(sequence fields)(sequence children)).
Definition raised r := map (fun ab=>napps(NClosed Raise.term)[v(fst ab);v(snd ab)])
 (List.combine(Run.args r)(History.marks r)).
Definition method r := nlams (Visit.exposed r ++ List.combine (Run.hypotheses r)
 (map (fun _=>Algebra.C)(earlier(schema r)))) (record r (raised r)(map v(Run.hypotheses r))).
Definition fold h := napps h (Raise.motive::map method ops).
Definition term := close(nlams[(70,Run.C);(71,History.atN(v 70))](fold(v 71)))eq_refl.
Definition result := Π Run.cell(Arrow(History.at_row V0)(lift_closed Algebra.cell)).
Theorem ranked : Typed ε term result. Proof. Retained.check_term. Qed.
Definition binders r := Visit.exposed r ++ List.combine(Run.hypotheses r)
 (map (fun p=>History.atN(Run.pattern p v))(earlier(schema r))).
Definition built r := napps(History.constructor r)(map v(History.marks r++History.given r++Run.hypotheses r)).
Definition written r := close(nlams(binders r)(fold(built r)))(ltac:(destruct r;reflexivity)).
Definition children r := map (fun i=>fold(v i))(Run.hypotheses r).
Definition expected r := close(nlams(binders r)(record r(raised r)(children r)))(ltac:(destruct r;reflexivity)).
Theorem writes r : written r =ᵝ expected r.
Proof. destruct r;apply (HeadConversionCheck.compare_sound 512);vm_compute;reflexivity. Qed.
Definition params := tree_args++[(70,Run.C);(71,History.atN(v 70))].
Definition inspect := close(nlams params(napps(NClosed Address.read)[v 0;v 1;fold(v 71)]))eq_refl.
Definition inspected_type := close(npis params Run.C)eq_refl.
Theorem inspected : Typed ε inspect inspected_type. Proof. Retained.check_term. Qed.
Print Assumptions ranked.
Print Assumptions writes.
Print Assumptions inspected.
