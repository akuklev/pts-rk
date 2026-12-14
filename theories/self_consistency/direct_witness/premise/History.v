(** A proof-relevant execution fold. At each instruction the method sees the
    generated data fields, the original evaluation proofs of its children,
    and their recursive results in the current motive. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRCheck.
From DirectWitness Require Import Run Machine Graph Retained.
From DirectBinder Require Import Shape.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.

Definition child_rows r := map (fun p=>proofN(pattern p v)) (earlier(schema r)).
Definition generators r := map (fun i=>Shape.gen(v i)) (Run.args r).
Definition method r := npis (data_args r)
 (fold_right nArrow (judgment (conclusion(schema r)))
   (generators r ++ child_rows r ++ map judgment (earlier(schema r)))).
Definition cases := (30,nArrow Run.C (NSort 4)) :: map (fun r=>(ntag r,method r)) ops.
Definition family := close (NLam 70 Run.C (npis cases (NApp(v 30)(v 70)))) eq_refl.
Definition at_row {n} (x:Term nat n) := app(lift_closed family)x.
Definition atN x := NApp(NClosed family)x.
Definition given r := seq 100 (length (earlier(schema r))).
Definition marks r := seq 110 (arity(schema r)).
Definition constructor r :=
 let prec := map (fun p=>atN(pattern p v)) (earlier(schema r)) in
 nlams (List.combine (marks r)(generators r) ++ List.combine (given r)(child_rows r) ++
        List.combine (hypotheses r) prec ++ cases)
 (napps(v(ntag r)) (map v (Run.args r) ++ map v (marks r) ++ map v (given r) ++
   map (fun i=>napps(v i) Run.inputs)(hypotheses r))).
Definition antecedents {n} (env:nat->Term nat n) r :=
 map (fun i=>Shape.G(env i)) (Run.args r) ++
 map (fun p=>proof_at(interpret env p))(earlier(schema r)) ++
 map (fun p=>at_row(interpret env p))(earlier(schema r)).
Definition result {n} (env:nat->Term nat n) r :=
 fold_right Arrow (at_row(interpret env (conclusion(schema r)))) (antecedents env r).
Lemma ranked : Typed ε family (Arrow Run.cell (𝓤 8)).
Proof. Retained.check_term. Qed.
Lemma open_rule r : Typed (Run.context 7) (compile_open(constructor r)) (result Run.variable r).
Proof.
 destruct r. all: eapply (HeadConversionCheck.infer_from_sorted 512);
 [apply (RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply (HeadConversionCheck.infer_sound 512);[apply (RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity].
Qed.
Definition forgetter r := nlams (data_args r ++ List.combine (marks r)(generators r) ++
 List.combine (given r)(child_rows r) ++ List.combine (hypotheses r)(child_rows r))
 (napps(Run.constructor r)(map v (given r))).
Definition forget := close (nlams [(70,Run.C);(71,atN(v 70))]
 (napps(v 71)(NClosed Run.family :: map forgetter ops))) eq_refl.
Definition forget_type := Π Run.cell (Arrow (at_row V0) (proof_at V0)).
Lemma forget_typed : Typed ε forget forget_type.
Proof. Retained.check_term. Qed.
Print Assumptions ranked.
Print Assumptions open_rule.
Print Assumptions forget_typed.
