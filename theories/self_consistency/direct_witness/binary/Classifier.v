(** The standard numbers enter as binary words. The decoded checker and both
    numerical values occur in the index of the final evaluation evidence. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From DirectWitness Require Import Machine Graph Run Reading Retained.
From DirectBinder Require Import Shape.
From DirectBinary Require Import Dictionary Unpack Literal Parse.
Import ListNotations CommonCodes Core Structural.
Local Abbreviation v := NVar.
Definition relation q x y := Run.proofN(Run.nodeN q(Run.nodeN x y)).
Definition integer_code := Run.quote (Graph.code integer).
Definition output := NClosed (Run.quote (num 1)).
Definition raw p w := Run.nodeN w(Run.nodeN p(NClosed Run.empty)).
Definition obligations :=
 [(10,Shape.gen(v 3));(11,Shape.gen(v 4));(12,relation (v 0)(v 1)(v 2));
 (13,relation (NClosed integer_code)(v 3)(v 5));(14,relation (NClosed integer_code)(v 4)(v 6));
 (17,Shape.gen(v 8));(18,relation(v 7)(v 3)(v 8));(15,relation (v 2)(raw(v 5)(v 6))output)].
Definition telescope := map (fun i=>(i,Run.C))[2;3;4;5;6;8]++obligations.
Definition classifier := close (nlams (map (fun i=>(i,Run.C))[0;1;7])(npis telescope(NClosed Bottom))) eq_refl.
Lemma classified : Typed ε classifier (Arrow Run.cell(Arrow Run.cell(Arrow Run.cell(𝓤 7)))).
Proof. Retained.check_term. Qed.
Definition Kusing {n} (d s parser:Term nat n) := app(app(app(lift_closed classifier)d)s)parser.
Definition K d s := Kusing (@Literal.term 0 d)(@Literal.term 0 s)(@Literal.term 0(code Parse.parser)).
Lemma sorted d s : Typed ε (K d s)(𝓤 7).
Proof. unfold K,Kusing; rewrite lift_closed_zero.
 repeat (eapply arrow_application;[|apply Literal.ranked]);exact classified. Qed.
Definition compile9 expr : Term nat 9 := match assemble expr [0;1;2;3;4;5;6;7;8] with Some t=>t|None=>𝓤 0 end.
Definition variable9 i:=compile9(v i).
Definition consumer := compile9(nlams (obligations++[(16,napps(NClosed classifier)[v 0;v 1;v 7])])
 (napps(v 16)(map v [2;3;4;5;6;8;10;11;12;13;14;17;18;15]))).
Definition row {n} (q x y:Term nat n) := Run.proof_at (Run.combine q(Run.combine x y)).
Definition expected {n} (env:nat->Term nat n) :=
 let p:=env 5 in let w:=env 6 in
 fold_right Arrow (Arrow (Kusing (env 0)(env 1)(env 7))(lift_closed Bottom))
 [Shape.G (env 3); Shape.G (env 4);row (env 0)(env 1)(env 2);
 row (lift_closed integer_code)(env 3)p;row(lift_closed integer_code)(env 4)w;
 Shape.G(env 8);row(env 7)(env 3)(env 8);row(env 2)(Run.combine w(Run.combine p(lift_closed Run.empty)))(lift_closed (Run.quote (num 1)))].
Lemma use_open : Typed (Run.context 9) consumer (expected variable9).
Proof.
 eapply (HeadConversionCheck.infer_from_sorted 512);
 [apply (RkCheck.check_ctx_sound 512); vm_compute; reflexivity
 |eapply (HeadConversionCheck.infer_sound 512); [apply (RkCheck.check_ctx_sound 512); vm_compute; reflexivity|vm_compute; reflexivity]
 |vm_compute; reflexivity].
Qed.
Definition specialize xs := replace (fun i=>values xs (Run.number i)) consumer.
Lemma ground xs : Typed ε (specialize xs)(expected(values xs)).
Proof.
 pose proof (typing_replace _ _ _ use_open 0 ε (fun i=>values xs (Run.number i))) as H.
 specialize (H ltac:(intro i; rewrite context_type; unfold cell_at;
 rewrite replace_lift_closed,lift_closed_zero;apply quote_typed)).
 unfold expected in *; cbn [fold_right] in *; repeat rewrite replace_arrow in H.
 unfold Kusing,Shape.G,row,proof_at,combine in *; repeat rewrite replace_application in H;
 repeat rewrite replace_lift_closed in H. exact H.
Qed.
Print Assumptions sorted.
Print Assumptions ground.
