(** Inspect just the final instruction of a variable history. Every case
    exposes full original premise proofs, independently of the observer. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Graph Retained.
From DirectBinder Require Import Shape Fields.
From DirectBinary Require Import Reuse Second.
From DirectPremise Require Import History.
Import ListNotations Core CommonCodes Structural.
Local Abbreviation v := NVar.
Definition exposed r := data_args r ++ List.combine (marks r)(generators r) ++ List.combine (given r)(child_rows r).
Definition case_type r := npis(exposed r)(judgment(conclusion(schema r))).
Definition branches := (30,nArrow Run.C(NSort 4))::map(fun r=>(ntag r,case_type r))ops.
Definition leaf r := nlams (exposed r ++ List.combine (hypotheses r)(map judgment (earlier(schema r))))
 (napps(v(ntag r))(map v (Run.args r++marks r++given r))).
Definition visit := close (nlams ([(70,Run.C);(71,atN(v 70))]++branches)
 (napps(v 71)(v 30::map leaf ops))) eq_refl.
Definition visit_type := close (npis ([(70,Run.C);(71,atN(v 70))]++branches) (NApp(v 30)(v 70))) eq_refl.
Theorem typed : Typed ε visit visit_type.
Proof. Retained.check_term. Qed.

Definition actual_binders := exposed compose ++ List.combine (hypotheses compose)
 (map (fun p=>atN(pattern p v))(earlier(schema compose))).
Definition built := napps (History.constructor compose) (map v(marks compose++given compose++hypotheses compose)).
Definition computed := close (nlams (actual_binders++branches)
 (napps (NClosed visit) ([pattern(conclusion(schema compose)) v;built]++Run.inputs))) eq_refl.
Definition answer := close (nlams (actual_binders++branches)
 (napps (v(ntag compose))(map v(Run.args compose++marks compose++given compose)))) eq_refl.
Theorem exact_children : computed =ᵝ answer.
Proof. apply (HeadConversionCheck.compare_sound 512);vm_compute;reflexivity. Qed.

(* Use the two certificates, the shared midpoint and the generated result
   of this actual instruction. The continuation consumes the rebuilt
   source code at the index computed by the original application reader. *)
Definition write y gy := napps (NClosed Reuse.build)[y;gy].
Definition continuation := npis [(150,Run.C)] (npis (List.combine(given compose)(child_rows compose))
 (NApp(v 151)(v 150))).
Definition extra := [(151,nArrow Run.C(NSort 4));(152,continuation)].
Definition consumer := close (nlams (exposed compose++extra)
 (napps(v 152)[write (v 4)(v 114);v 100;v 101])) eq_refl.
Definition consumer_type := close (npis (exposed compose++extra) (NApp(v 151)(write (v 4)(v 114)))) eq_refl.
Lemma consumer_typed : Typed ε consumer consumer_type.
Proof. Retained.check_term. Qed.
Theorem physical_application j :
 app(app Reuse.build (Run.quote(Reuse.actual j)))(Shape.provide(Reuse.actual j)) =ᵝ Fields.encode(Second.result j).
Proof. apply Reuse.same_source. Qed.
Print Assumptions typed.
Print Assumptions exact_children.
Print Assumptions consumer_typed.

(** Install the source reader as the actual composition method of visit.
    Its continuation chooses a target at the parent index. *)
Definition sequence_type := npis (data_args compose ++ List.combine(given compose)(child_rows compose) ++ [(150,Run.C)])
 (judgment(conclusion(schema compose))).
Definition slot r := match r with
 | compose=>(152,sequence_type)
 | _=>(ntag r,case_type r)
 end.
Definition hooks := (30,nArrow Run.C(NSort 4))::map slot ops.
Definition attached r := match r with
 | compose=>nlams (exposed compose)
   (napps(v 152)(map v(Run.args compose++given compose)++[write(v 4)(v 114)]))
 | _=>v(ntag r) end.
Definition walk := close (nlams ([(70,Run.C);(71,atN(v 70))]++hooks)
 (napps(NClosed visit)([v 70;v 71;v 30]++map attached ops))) eq_refl.
Definition walk_type := close (npis ([(70,Run.C);(71,atN(v 70))]++hooks) (NApp(v 30)(v 70))) eq_refl.
Theorem walk_typed : Typed ε walk walk_type.
Proof. Retained.check_term. Qed.
Definition on_composition := close (nlams (actual_binders++hooks)
 (napps(NClosed walk)([pattern(conclusion(schema compose))v;built]++map(fun h=>v(fst h))hooks))) eq_refl.
Definition continued := close (nlams(actual_binders++hooks)
 (napps(v 152)(map v(Run.args compose++given compose)++[write(v 4)(v 114)]))) eq_refl.
Theorem continued_exactly : on_composition =ᵝ continued.
Proof. apply (HeadConversionCheck.compare_sound 512);vm_compute;reflexivity. Qed.
Print Assumptions walk_typed.
Print Assumptions continued_exactly.
