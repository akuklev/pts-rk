(** The final positive row exposes algebra values in its methods. Choose the
    final log algebra first, then write each data field and recursive result
    at that very algebra. The padding puts the constant motive at U5. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Graph Retained.
From DirectAlgebra Require Import Algebra.
From DirectWord Require Import Trace.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Definition delayed := nArrow Algebra.C (v 80).
Definition motive := NLam 90 (v 80) delayed.
Definition now e := NApp e(NClosed Algebra.empty).
Definition pair l r := napps(v 82)[l;r].
Definition sequence := fold_right pair (v 81).
Definition record r fields children := pair(Algebra.read(NClosed(Algebra.quote(num(Trace.case_id r)))))
 (pair(sequence fields)(sequence children)).
Definition method r := nlams (Algebra.rule_args r++map(fun i=>(i,delayed))(Run.hypotheses r)++[(91,Algebra.C)])
 (record r (map v(Run.args r))(map(fun i=>now(v i))(Run.hypotheses r))).
Definition observe h := now(napps h(map v [80;81;82]++motive::map method ops)).
Definition relation j := NApp(NClosed(Algebra.relation implications))j.
Definition params := [(70,Algebra.C);(71,relation(v 70))].
Definition term := close(nlams(params++Algebra.algebra)(observe(v 71)))eq_refl.
Definition result := close(npis params Algebra.C)eq_refl.
Theorem ranked : Typed ε term result. Proof. Retained.check_term. Qed.
Definition binders r := map(fun i=>(i,Algebra.C))(Run.args r)++
 List.combine (Run.hypotheses r)(map (Algebra.premise implications)(earlier(schema r))).
Definition built r := napps(Algebra.instantiate implications r)(map v(Run.hypotheses r)).
Definition written r := close(nlams(binders r++Algebra.algebra)(observe(built r)))(ltac:(destruct r;reflexivity)).
Definition expected r := close(nlams(binders r++Algebra.algebra)(record r
 (map(fun i=>Algebra.read(v i))(Run.args r))(map(fun i=>observe(v i))(Run.hypotheses r))))
 (ltac:(destruct r;reflexivity)).
Theorem writes r : written r =ᵝ expected r.
Proof. destruct r;apply(HeadConversionCheck.compare_sound 512);vm_compute;reflexivity. Qed.
Print Assumptions ranked.
Print Assumptions writes.
