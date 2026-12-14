From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Graph Observation.
From DirectBinary Require Import Language Standard.
From DirectPremise Require Import Composition History Execution Visit Hybrid Separator Realization Automaton Gate Small.
Import Core CommonCodes.
Definition every_computation : forall p x, {h:closed_term|Typed ε h (History.at_row(Run.quote(claim p x (run p x))))} :=
 Execution.full.
Definition every_pair : forall p w,{u:closed_term|Typed ε u
 (Arrow(Standard.observed Op.BottomQuery p w)(Arrow(Hybrid.classifier Op.BottomQuery)Bottom))} :=
 Hybrid.instance Op.BottomQuery.
Definition literal_use p w (a:accepts Published.A p w=true) t (T:Typed ε t(Hybrid.classifier Op.BottomQuery)) :
 Typed ε (app(proj1_sig(Hybrid.attack Op.BottomQuery p w a))t)Bottom := Gate.bottom_use p w a t T.
Definition both_premises : Visit.on_composition =ᵝ Visit.continued := Visit.continued_exactly.
Definition table_for p x : {l:list Separator.step|
 (forall r xs, Forall(fun j=>Separator.finite_test l j=true)(Separator.children r xs) ->
    Separator.finite_test l (Separator.parent r xs)=true) /\
 forall y, Separator.finite_test l (claim p x y)=true <-> y=run p x} := Separator.separates p x.
Definition pts_for p x : {l:list Separator.step|forall y, Realization.result l (claim p x y) =ᵝ
 Realization.flag(Dictionary.equal y (run p x))} := Realization.exact_run p x.
Definition missing_argument q : forall T,~Typed (ε & Run.cell)
 (app CommonCodes.V0(Structural.selector_type(S q)))T := Automaton.no_raw_state q.
Definition wrong_motive : ~Typed ε Small.guarded (Arrow Run.cell(𝓤 1)) := Small.cannot_specialize.
Definition actual_rejection : forall w, Gate.check_type Op.ProofQuery 1 w =ᵝ Bottom := Gate.negative_control.
Print Assumptions every_computation.
Print Assumptions every_pair.
Print Assumptions literal_use.
Print Assumptions both_premises.
Print Assumptions table_for.
Print Assumptions pts_for.
Print Assumptions missing_argument.
Print Assumptions wrong_motive.
Print Assumptions actual_rejection.
