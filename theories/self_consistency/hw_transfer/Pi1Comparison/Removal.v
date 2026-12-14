(** Attempt to remove a witness by a local inference, keeping a free
    parameter fixed.  Negative equality alone detects totality of the cut. *)
From Hw Require Import Theories Syntax Hilbert SuperexponentialCut EAInterpretation
 HSetSemantics EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
 EANativeModelLaws EASumSemantics EACutSumSemantics.
From Pi1Models Require Arithmetic Model TowerCut.
From Pi1Reification Require Cuts.
Unset Implicit Arguments.

Definition predicate two x := if two:bool then double_superexp_cut_formula x else superexp_cut_formula x.
Definition avoids := Not(Eq (Var 0)(Var 1)).
Definition removal two := All(Imp(All(Imp(predicate two (Var 0))avoids))(All avoids)).

Lemma law M (classic:h_classical)(hm:er_model M) rho two :
 er_formula_denote M rho(removal two) <-> forall x,eas_domain M(Cuts.domain two)x.
Proof.
 pose(A:=er_model_algebra M hm).
 assert(guard:forall tau:er_valuation M, er_formula_denote M tau(predicate two (Var 0)) <->
   eas_domain M(Cuts.domain two)(tau 0)).
 { intro tau;destruct two;[apply (eas_double_superexp_value M A)|apply (eas_superexp_value M A)];apply er_var_eval,A. }
 assert(avoid:forall x a,er_formula_denote M(er_extend M x(er_extend M a rho))avoids
    <-> ~er_equality M x a).
 { intros x a;change ((~er_formula_denote M(er_extend M x(er_extend M a rho))(Eq(Var 0)(Var 1))) <-> ~er_equality M x a). rewrite (er_eq_values M A _ _ _ _ _ (er_var_eval M A _ 0)(er_var_eval M A _ 1));reflexivity. }
 change ((forall a,(forall x,er_formula_denote M(er_extend M x(er_extend M a rho))(predicate two (Var 0))->
  er_formula_denote M(er_extend M x(er_extend M a rho))avoids) ->
  forall x,er_formula_denote M(er_extend M x(er_extend M a rho))avoids) <-> forall x,eas_domain M(Cuts.domain two)x).
 split.
 - intros all a;apply classic;intro outside. apply (fun h => proj1(avoid a a) h (er_eq_refl M A a)).
   apply all;intros x inside;apply (proj2(avoid x a));intro eq;apply outside.
   apply (proj1(eas_one_slot M A (Cuts.domain two) (fun _=>x) (fun _=>a)
     ltac:(destruct two;reflexivity) eq)).
   exact(proj1(guard _)inside).
 - intros everywhere a relative x;apply relative,guard,everywhere.
Qed.

Theorem no_local_removal (classic:h_classical) two : ~Provable TEA(removal two).
Proof.
 intro proof;pose(M:=Arithmetic.model);pose(hm:=Model.ea classic).
 pose proof(proj1(law M classic hm (fun _=>TowerCut.half_tower) two)
    (er_provable_sound M classic hm _ proof _))as all.
 destruct(TowerCut.escape classic)as [_ [_ outside]];apply outside.
 destruct two;[apply all|]. pose(A:=er_model_algebra M hm).
 destruct(er_zero_total M A)as [z hz].
 apply(eas_double_superexp_contains_pairs M classic hm TowerCut.half_tower z TowerCut.half_tower
   (all _) (all z)).
 apply(proj2(er_add_zero_iff M A (ean_model_base_laws M classic hm) _ z _ hz)),er_eq_refl,A.
Qed.
Print Assumptions law.
Print Assumptions no_local_removal.
