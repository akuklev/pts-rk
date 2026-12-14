(** The old positive-query inputs even refute an internal uniform
    assertion that the reported source has an outer node. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck DirectREval.
From DirectWitness Require Import Run Machine Observation Retained.
From DirectBinder Require Import Shape Cursor.
From DirectBinary Require Import Language Evaluate Formula Classifier Standard Literal Dictionary Parse Second Control.
From DirectWord Require Import Alias Telescope.
Import ListNotations Core CommonCodes Structural.
Local Abbreviation v := NVar.

Definition unit_type : Term nat 0 := Π (𝓤 0) (𝓤 0).
Definition unit_term : Term nat 0 := lam (𝓤 0) (𝓤 0).
Definition node_case : Term nat 0 := lam (𝓤 1) (lam (𝓤 1) (lift_closed unit_type)).
Definition presence x := napps x [NSort 1;NClosed Bottom;NClosed node_case].
Definition present {n} (x:Term nat n) := app(app(app x (𝓤 1)) (lift_closed Bottom)) (lift_closed node_case).
Lemma empty_case : present Run.empty =ᵝ Bottom.
Proof. apply (RkEval.convert_equal_sound 128); vm_compute; reflexivity. Qed.
Definition test_fork := close (nlams [(0,Run.C);(1,Run.C)] (NClosed unit_term)) eq_refl.
Lemma fork_case : Typed ε test_fork
 (close (npis [(0,Run.C);(1,Run.C)] (presence (Run.nodeN (v 0)(v 1)))) eq_refl).
Proof. Retained.check_term. Qed.

Definition check_source := close (nlams (map (fun i=>(i,Run.C))[0;1;7])
 (npis Classifier.telescope (presence (v 8)))) eq_refl.
Lemma check_sorted : Typed ε check_source (Arrow Run.cell(Arrow Run.cell(Arrow Run.cell(𝓤 7)))).
Proof. Retained.check_term. Qed.
Definition at_codes {n} (d b p:Term nat n) := app(app(app(lift_closed check_source)d)b)p.
Definition task q := let pack:=Standard.package(Standard.image q) in
 at_codes (@Literal.term 0 (Graph.code(fst pack))) (@Literal.term 0 (snd pack)) (@Literal.term 0 (Graph.code Parse.parser)).
Local Opaque Standard.package Evaluate.compiler Formula.query.
Lemma task_rank q : Typed ε (task q) (𝓤 7).
Proof. unfold task,at_codes;rewrite lift_closed_zero.
 repeat (eapply arrow_application;[|apply Literal.ranked]);exact check_sorted. Qed.

Definition consumer := compile9(nlams (Classifier.obligations++[(16,napps(NClosed check_source)(map v [0;1;7]))])
 (napps(v 16)(map v [2;3;4;5;6;8;10;11;12;13;14;17;18;15]))).
Definition expected {n} (env:nat->Term nat n) :=
 let P:=env 5 in let W:=env 6 in
 fold_right Arrow (Arrow (at_codes(env 0)(env 1)(env 7)) (present (env 8)))
 [Shape.G (env 3); Shape.G (env 4);row (env 0)(env 1)(env 2);
 row (lift_closed integer_code)(env 3)P;row(lift_closed integer_code)(env 4)W;
 Shape.G(env 8);row(env 7)(env 3)(env 8);row(env 2)(Run.combine W(Run.combine P(lift_closed Run.empty)))(lift_closed (Run.quote (num 1)))].
Lemma use_open : Typed (Run.context 9) consumer (expected variable9).
Proof. eapply (HeadConversionCheck.infer_from_sorted 512);
 [apply (RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply (HeadConversionCheck.infer_sound 512);[apply (RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Lemma ground xs : Typed ε (replace (fun i=>values xs (Run.number i)) consumer) (expected(values xs)).
Proof.
 pose proof (typing_replace _ _ _ use_open 0 ε (fun i=>values xs (Run.number i))) as H.
 specialize (H ltac:(intro i; rewrite context_type; unfold cell_at;
 rewrite replace_lift_closed,lift_closed_zero;apply quote_typed)).
 unfold expected in *;cbn [fold_right] in *;repeat rewrite replace_arrow in H.
 unfold at_codes,present,Shape.G,row,proof_at,combine in *;repeat rewrite replace_application in H;
 repeat rewrite replace_lift_closed in H;exact H.
Qed.
Definition refuter (j:nat) : {r:Term nat 0 | Typed ε r (Arrow (task Op.ProofQuery) Bottom)}.
Proof.
 pose (p:=Check.quote(Second.before j)). pose (w:=proj1_sig(Control.witness j)).
 pose (xs:=Telescope.registers Op.ProofQuery p w (singleton p) tip).
 pose proof (ground xs) as T.
 change (Typed ε (replace (fun i=>values xs (Run.number i)) consumer) (fold_right Arrow (Arrow (at_codes(values xs 0)(values xs 1)(values xs 7))
 (present Run.empty)) (Telescope.domains xs))) in T.
 destruct (Telescope.supply _ _ _ T (Telescope.actual_application j)) as [t H]. exists t.
 eapply tConv;[exact H|eapply Standard.arrow_sorted;[apply task_rank|apply Standard.bottom_sorted]|].
 apply arrow_beta;[|apply empty_case]. unfold task,at_codes.
 repeat (apply beta_app;[|apply Literal.agrees]);reflexivity.
Defined.
Print Assumptions fork_case.
Print Assumptions check_sorted.
Print Assumptions refuter.
