(** Inspect an open evaluator proof by folding it once for each algebra of
    the output Church cell. Its motive has rank one. The emitted tree
    retains each rule's data fields and each immediate premise trace. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting Inversions Typing Ranks.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.

From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectREval.
From DirectBinder Require Import Shape.
From DirectWitness Require Import Machine Graph Run Retained.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Definition algebra := [(80,NSort 0);(81,v 80);(82,nArrow(v 80)(nArrow(v 80)(v 80)))].
Definition params := map v [80;81;82].
Definition fold_cell x := napps x params.
Definition pair x y := napps (v 82) [x;y].
Definition sequence := fold_right pair (v 81).
Definition case_id r := ntag r - 40.
Definition lift_result := nArrow (NSort 0)(v 80).
Definition motive := NLam 90 Run.C lift_result.
Definition result_of h := NApp h (NSort 0).
Definition record r fields children :=
 pair (fold_cell(NClosed(Run.quote(num(case_id r)))))
 (pair (sequence fields) (sequence children)).
Definition handler r := nlams (data_args r ++ map (fun i=>(i,lift_result)) (hypotheses r) ++ [(91,NSort 0)])
 (record r (map (fun i=>fold_cell(v i))(args r)) (map (fun i=>result_of(v i))(hypotheses r))).
Definition read_open h := result_of(napps h (motive :: map handler ops)).
Definition read := close (nlams ([(70,Run.C);(71,proofN(v 70))] ++ algebra) (read_open(v 71))) eq_refl.
Definition read_type := Π Run.cell (Arrow (proof_at V0) Run.cell_at).
Lemma typed : Typed ε read read_type.
Proof. Retained.check_term. Qed.

(* At a composition the shared middle value is field 3 in both premise
   claims. The subproofs below are open variables at their exact rows.
   Check the eliminator's computation under all nine data/proof binders. *)
Definition composition := schema compose.
Definition subproofs := List.combine (hypotheses compose)
 (map (fun p=>proofN(pattern p v)) (earlier composition)).
Definition binders := data_args compose ++ subproofs.
Definition built := napps (Run.constructor compose) (map v (hypotheses compose)).
Definition claimed := pattern (conclusion composition) v.
Definition from_parent := close (nlams binders (napps(NClosed read)[claimed;built])) eq_refl.
Definition from_children := close (nlams (binders++algebra)
 (record compose (map (fun i=>fold_cell(v i))(args compose))
 (map (fun i=>read_open(v i))(hypotheses compose)))) eq_refl.
Definition composition_type := close (npis binders Run.C) eq_refl.
Lemma composed : Typed ε from_parent composition_type.
Proof. Retained.check_term. Qed.
Theorem opens_both : from_parent =ᵝ from_children.
Proof. apply (HeadConversionCheck.compare_sound 512); vm_compute; reflexivity. Qed.

(* The source-side tree cursor expects structural generation at this very
   returned trace. A direct graph motive returning that evidence would
   have to take values in U1. Measure the actual requested family. *)
Definition row_binders := [(70,Run.C);(71,proofN(v 70))].
Definition generation := close (nlams row_binders
 (Shape.gen(napps(NClosed read)[v 70;v 71]))) eq_refl.
Definition returns rank := close (npis row_binders (NSort rank)) eq_refl.
Lemma generation_rank : Typed ε generation (returns 6).
Proof. Retained.check_term. Qed.
Theorem low_generation_impossible : ~Typed ε generation (returns 1).
Proof.
 intro H;pose proof (uniqueness_of_typing ε _ _ _ generation_rank H) as E.
 apply equiv_Π_inversion in E as [_ E]. apply equiv_Π_inversion in E as [_ E].
 apply equiv_𝓤_inversion in E;discriminate.
Qed.
Print Assumptions generation_rank.
Print Assumptions low_generation_impossible.
Print Assumptions typed.
Print Assumptions composed.
Print Assumptions opens_both.
