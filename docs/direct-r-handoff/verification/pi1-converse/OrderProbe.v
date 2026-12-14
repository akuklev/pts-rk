From Stdlib Require Import Lists.List.
From Hw Require Import Theories Syntax Hilbert EAInterpretation HFiniteMarginSemantics.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks.
From CutTransfer Require Transfer.
From OrderReflection Require Matrix Converse.
Import ListNotations.
Definition transitivity := Matrix.implies (Matrix.below 2 1)
 (Matrix.implies (Matrix.below 1 0)(Matrix.below 2 0)).
Definition antisymmetry := Matrix.implies (Matrix.below 0 1)
 (Matrix.implies (Matrix.below 1 0)(Matrix.same 0 1)).
Example controls : Matrix.test 3 transitivity=true /\ Matrix.test 2 antisymmetry=true /\
 Matrix.test 2 (Matrix.implies(Matrix.below 0 1)(Matrix.below 1 0))=false /\
 Matrix.eval(fun i=>nth i [1;0] 0)(Matrix.below 0 1)=false.
Proof. repeat split;reflexivity. Qed.

Theorem from_literal n p m b t (within:Hw.Syntax.scoped n(Matrix.code p)=true)
 (typed:@typ nat RankSorts 0 ε t (Transfer.classifier(hfm_prefix n(Matrix.code p))m b)):
 Provable TEA(ea_superexp_translation(hfm_prefix n(Matrix.code p))) /\
 Provable TEA(ea_double_superexp_translation(hfm_prefix n(Matrix.code p))).
Proof. exact(Converse.reflect_stage n p within m b (exist _ t typed)). Qed.
Print Assumptions controls.
Print Assumptions from_literal.
