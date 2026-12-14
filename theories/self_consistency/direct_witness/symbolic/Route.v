(** Compute the input address required by the stripping loop in one fixed
    PTS term. Realize structural generation at this very address by
    choosing the requested generation motive before folding the fuel. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRFiniteTables.
From DirectWitness Require Import Run Machine Retained.
From DirectBinder Require Import Shape.
From DirectSymbolic Require Import Address Words Laws AddressLaws Demand.
Import Core CommonCodes Structural FiniteTables ListNotations.
Local Abbreviation v := NVar.
Definition right_bit := NClosed(Run.quote(num 1)).
Definition gen_bit := NClosed(Shape.provide(num 1)).
Definition obs x := napps x(map v[20;21;22]).
Definition advance := nlams[(31,v 20);(32,v 20)](napps(v 22)[obs right_bit;v 32]).
Definition path := close(nlams ([(0,Run.C);(1,Run.C)]++Run.fields)
 (napps(v 0)[v 20;obs(v 1);advance]))eq_refl.
Definition at_ f p := napps(NClosed path)[f;p].
Definition params := [(70,Run.C);(71,Shape.gen(v 70));(72,Run.C);(73,Shape.gen(v 72))].
Definition motive x := NApp(v 10)x.
Definition care := [(80,Run.C);(81,Run.C)].
Definition act := at_ (NClosed Run.empty).
Definition empty_motive := NLam 89 Run.C(motive(act(v 89))).
Definition empty_case := nlams(care++[(82,motive(act(v 80)));(83,motive(act(v 81)))])
 (napps(v 12)[act(v 80);act(v 81);v 82;v 83]).
Definition on_empty := napps(v 73)[empty_motive;v 11;empty_case].
Definition row x := motive(at_ x(v 72)).
Definition branch := nlams(care++[(82,row(v 80));(83,row(v 81))])
 (napps(v 12)[right_bit;at_(v 81)(v 72);napps gen_bit Shape.args;v 83]).
Definition provide := close(nlams(params++Shape.fields)
 (napps(v 71)[NLam 89 Run.C(row(v 89));on_empty;branch]))eq_refl.
Definition goal := close(npis params(Shape.gen(at_(v 70)(v 72))))eq_refl.
Theorem ranked : Typed ε path(Arrow Run.cell(Arrow Run.cell Run.cell)). Proof. Retained.check_term. Qed.
Theorem generated : Typed ε provide goal. Proof. Retained.check_term. Qed.
Definition site := close(nlams(params++[(74,Algebra.C)])
 (napps(NClosed Address.read)[at_(v 70)(v 72);napps(NClosed provide)(map v[70;71;72;73]);v 74]))eq_refl.
Lemma reads : Typed ε site (close(npis(params++[(74,Algebra.C)])Run.C)eq_refl).
Proof. Retained.check_term. Qed.
Print Assumptions ranked.
Print Assumptions generated.
Print Assumptions reads.
