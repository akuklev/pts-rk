(** Ascribe the result to the original checker lines, then spell out both
    arithmetic alternatives and the positive witness control independently. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories.
From Uniform Require Selector.
From UniformTest Require Hierarchy Selected.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Language Names Numerals Readback Controls Positive TermReadback.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Local Definition a := H.Var 0.
Local Definition diagonal := Theories.hierarchy_formula a (Theories.vh a).
Local Definition claim := H.All diagonal.
Definition old_fails := Hierarchy.no_transport.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation v1 := (variable (fsucc fzero)).
Local Definition stopped : formula 0 := existential (conjunction (Selector.boundary v0)
 (existential (conjunction (Selector.level v1 v0)
  (Language.read (Carrier.segment v0) Uniform.Language.empty
    (Language.translate 0 (fun _=>(Uniform.Language.N 0,Uniform.Language.N 0)) claim))))).
Local Definition closed := Language.read Carrier.cut (@Uniform.Language.empty 0)
 (Names.translate_term_model 0 (fun _=>Names.Name (Uniform.Language.N 0)(Uniform.Language.N 0)(Uniform.Language.N 0)) claim).
Theorem test :
 Theories.check_proof Theories.TH
 (Hilbert.gen_certificate (Hilbert.ax_certificate (Theories.HV a (Theories.vh a)) diagonal) diagonal) claim=true /\
 derives [] (conjunction (implication Selector.finite_branch stopped)
    (implication (neg Selector.finite_branch) (conjunction Selector.closed_branch closed))).
Proof. exact Names.checked. Qed.

Theorem rank_in_R {n} G (g b : term n) k h
 (stop:derives G(Selector.boundary g)) (size:derives G(Selector.level g b))
 (row:derives G(Graphs.admitted (Carrier.segment b) (numeral k) h)):
 derives G(equal h (numeral(Readback.rank k))).
Proof.
 exact (CarrierLaw.unique G (Carrier.segment b) _ _ _ row (Controls.finite_ranks G g b k stop size)).
Qed.

Theorem independent_arguments :
 Theories.hierarchy_formula (H.Var 0) (H.Var 1) = H.Iff Positive.left Positive.right /\
 @derives 0 [] (conjunction
  (Language.read Carrier.cut Uniform.Language.empty
   (Names.translate_term_model 0 (fun i=>match i with 0=>Controls.name 1|_=>Controls.name 0 end) Positive.left))
  (Language.read Carrier.cut Uniform.Language.empty
   (Names.translate_term_model 0 (fun i=>match i with 0=>Controls.name 1|_=>Controls.name 0 end) Positive.right))).
Proof. split;[reflexivity|exact Positive.continuing]. Qed.
Print Assumptions test.
Print Assumptions rank_in_R.
Print Assumptions independent_arguments.
Print Assumptions old_fails.
