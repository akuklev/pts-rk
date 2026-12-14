(** Proof spines at the original classifier. Universal elimination records
    the actual second PTS argument certifying admission to Good. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder
 DirectRFunctionalTranslation DirectRFunctionalTerms DirectRFunctionalSyntax DirectRTheorem7.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix Transfer.
From Pi1Limits Require Import FiniteCostReadCriterion.
From Pi1Limits Require GoodObservation GoodObservationBoolean GoodObservationOpaque FirstOrderModel.
Import ListNotations DirectRKernel.Core Structural NegativeLogic Codes FirstOrder.
Unset Implicit Arguments.

Local Abbreviation term0 := FunctionalTerms.closed_translation.
Definition at_type t p := DirectRKernel.Core.Typed ε t (sentence_translation p).

Inductive spine : formula 0 -> Term nat 0 -> Prop :=
| deduction p (d:FunctionalSyntax.derives nil p) :
    spine p (proj1_sig (Theorem7.effective_deduction p d))
| opaque a t : at_type t (GoodObservationBoolean.formula_of a) -> spine (GoodObservationBoolean.formula_of a) t
| application a b f x : spine (implication a b) f -> spine a x -> spine b (app f x)
| guarded_instance a f t g : spine (universal a) f -> DirectRKernel.Core.Typed ε g (GoodAt (term0 t)) ->
    spine (FunctionalSyntax.instantiate a t) (app (app f (term0 t)) g).

Lemma typed p t (path:spine p t) : at_type t p.
Proof.
 induction path as [p d|a t ht|a b f x pf hf px hx|a f t g pf hf admission].
 - exact (proj2_sig (Theorem7.effective_deduction p d)).
 - exact ht.
 - exact (arrow_application _ _ _ _ _ hf hx).
 - pose proof (FunctionalTerms.closed_term_typed t) as arg.
   pose proof (DirectRKernel.Core.tApp hf arg) as fn.
   change (DirectRKernel.Core.Typed ε (app f (term0 t))
     (PTSrk.Syntax.subst (Arrow (GoodAt V0) (translate_formula a (FirstOrder.extend FunctionalTerms.empty_env))) (term0 t))) in fn.
   rewrite subst_arrow in fn. unfold at_type,sentence_translation.
   rewrite FunctionalTranslation.instantiate_translation.
   exact (arrow_application _ _ _ _ _ fn admission).
Qed.

Open Scope pack_scope.
Lemma arithmetic_observation {M:ea_rel_structure} (classic:h_classical) (hm:er_model M) :
 FirstOrderModel.formula_at (arithmetic(M:=M)) empty_env GoodObservation.law.
Proof.
 intros x y. change (y==0 \/ x<=x*y).
 destruct (discrete classic hm 0 y (zero_le classic hm y)) as [eq|pos].
 - left;now symmetry.
 - right;exact (mul_lower classic hm x y pos).
Qed.

Theorem read_spine {M:ea_rel_structure} (classic:h_classical) (hm:er_model M)
 p t (path:spine p t) : FirstOrderModel.formula_at (arithmetic(M:=M)) empty_env p.
Proof.
 induction path as [p d|a t ht|a b f x pf hf px hx|a f t g pf hf admission].
 - apply (FirstOrderModel.sound _ congruent (schemes classic hm) classic nil _ d empty_env).
   intros a h;inversion h.
 - pose proof (GoodObservationBoolean.table a) as truth.
   rewrite (GoodObservationOpaque.decode a t ht) in truth.
   apply (FirstOrderModel.sound _ congruent (schemes classic hm) classic _ _ truth empty_env).
   intros q [<-|[]]. apply arithmetic_observation;assumption.
 - exact (hf hx).
 - apply (proj2 (FirstOrderModel.instance _ congruent _ _ empty_env)). apply hf.
Qed.

Theorem read_diagram (classic:h_classical) g p t (path:spine (Reading.close g p) t) :
 Provable TEA (reading g p).
Proof.
 apply (@ea_model_semantic_completeness classic);[apply FiniteCostReadEA.formed|apply FiniteCostReadEA.formed|].
 intros M hm rho top per data. exact (matrix_at classic hm rho top per data g p (read_spine classic hm _ t path)).
Qed.

Theorem reflect (classic:h_classical) phi (legal:pi1_pred_sentenceb phi=true) m b t
 (path:spine (Reading.close (Prefix.stage b) (full_nat_translation m phi)) t) :
 Provable TEA (ea_superexp_translation phi).
Proof. exact (D_MP (at_stage classic phi legal m b) (read_diagram classic _ _ t path)). Qed.

(** Arbitrary R continuations of a reflected opaque premise may use all
    logical and arithmetic rules, including quantifiers. *)
Definition continue a p (d:FunctionalSyntax.derives (GoodObservationBoolean.formula_of a :: nil) p) t :=
 app (proj1_sig (Theorem7.effective_deduction _ (FunctionalSyntax.implication_intro 0 nil _ _ d))) t.

Lemma continuation a p d t (ht:at_type t (GoodObservationBoolean.formula_of a)) :
 spine p (continue a p d t).
Proof.
 exact (application _ _ _ _ (deduction _ (FunctionalSyntax.implication_intro 0 nil _ _ d)) (opaque a t ht)).
Qed.

Theorem strictly_extends_R :
 exists p t, spine p t /\ at_type t p /\ ~FunctionalSyntax.derives nil p.
Proof.
 destruct GoodObservation.realized as [t ht].
 exists GoodObservation.law,t;split;[exact (opaque GoodObservationBoolean.good t ht)|split;[exact ht|apply GoodObservation.outside_R]].
Qed.

Print Assumptions typed.
Print Assumptions read_spine.
Print Assumptions reflect.
Print Assumptions strictly_extends_R.
