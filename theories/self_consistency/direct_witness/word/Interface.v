(** Parameterize the common word reader without adding a binder to the
    claims the caller must establish. The old eight rows are a literal
    instance of the same schema. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Run Machine Retained.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Classifier Literal.
Import ListNotations Core CommonCodes Structural.
Local Abbreviation v := NVar.

Definition premises arith :=
 [(10,Shape.gen(v 3));(11,Shape.gen(v 4));(12,relation (v 0)(v 1)(v 2));
 (13,relation arith (v 3)(v 5));(14,relation arith (v 4)(v 6));
 (17,Shape.gen(v 8));(18,relation(v 7)(v 3)(v 8));(15,relation (v 2)(raw(v 5)(v 6))output)].
Lemma old_layout : premises (NClosed Classifier.integer_code)=Classifier.obligations.
Proof. reflexivity. Qed.

Definition ports := [2;3;4;5;6;8].
Definition template := close (nlams (map (fun i=>(i,Run.C)) [0;1;7;9])
 (npis (map (fun i=>(i,Run.C)) ports ++ premises (v 9)) (NClosed Bottom))) eq_refl.
Lemma template_typed : Typed ε template (Arrow Run.cell (Arrow Run.cell (Arrow Run.cell (Arrow Run.cell (𝓤 7))))).
Proof. Retained.check_term. Qed.
Definition use_at {n} (decoder book parser integer:Term nat n) :=
 app (app (app (app (lift_closed template) decoder) book) parser) integer.
Definition target d b p i := use_at (@Literal.term 0 d) (@Literal.term 0 b) (@Literal.term 0 p) (@Literal.term 0 i).
Lemma ranked d b p i : Typed ε (target d b p i) (𝓤 7).
Proof. unfold target,use_at;rewrite lift_closed_zero.
 repeat (eapply arrow_application;[|apply Literal.ranked]);exact template_typed. Qed.

Definition compile10 expr : Term nat 10 := match assemble expr (seq 0 10) with Some t=>t|None=>𝓤 0 end.
Definition variable i:=compile10(v i).
Definition consumer := compile10(nlams (premises (v 9) ++ [(16,napps (NClosed template) (map v [0;1;7;9]))])
 (napps(v 16)(map v (ports++[10;11;12;13;14;17;18;15])))).
Definition types {n} (env:nat->Term nat n) :=
 [Shape.G (env 3);Shape.G (env 4);row (env 0)(env 1)(env 2);
 row (env 9)(env 3)(env 5);row (env 9)(env 4)(env 6);Shape.G(env 8);
 row (env 7)(env 3)(env 8);row (env 2)(Run.combine (env 6)(Run.combine (env 5)(lift_closed Run.empty)))
 (lift_closed(Run.quote(num 1)))].
Definition expected {n} (env:nat->Term nat n) := fold_right Arrow
 (Arrow (use_at (env 0)(env 1)(env 7)(env 9)) (lift_closed Bottom)) (types env).
Lemma use_open : Typed (Run.context 10) consumer (expected variable).
Proof. eapply (HeadConversionCheck.infer_from_sorted 512);
 [apply (RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply (HeadConversionCheck.infer_sound 512);[apply (RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Definition specialize xs := replace (fun i=>values xs (Run.number i)) consumer.
Lemma ground xs : Typed ε (specialize xs) (expected (values xs)).
Proof.
 pose proof (typing_replace _ _ _ use_open 0 ε (fun i=>values xs (Run.number i))) as H.
 specialize (H ltac:(intro i; rewrite context_type; unfold cell_at;
 rewrite replace_lift_closed,lift_closed_zero;apply quote_typed)).
 unfold expected,types in *;cbn [fold_right] in *;repeat rewrite replace_arrow in H.
 unfold use_at,Shape.G,row,proof_at,combine in *; repeat rewrite replace_application in H;
 repeat rewrite replace_lift_closed in H;exact H.
Qed.
Print Assumptions old_layout.
Print Assumptions template_typed.
Print Assumptions use_open.
Print Assumptions ground.
