(** Original annotated PTS witnesses at an externally selected finite level. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R.functional Require DirectRFirstOrder DirectRFunctionalSyntax DirectRTheorem7.
From Hw Require Theories HSetoidSemantics ProofCode.
From AppendixA Require FiniteModel.
From Fragments Require CodedFragments.
From Robinson Require ModelDiagram.

Local Abbreviation witness A :=
  { t : Term nat 0 | @typ nat RankSorts 0 ε t (DirectRFirstOrder.FirstOrder.sentence_translation A) }.

Definition truth_witness m rho p
    (h : HSetoidSemantics.hs_formula_denote (FiniteModel.model m) rho p) :
    witness (ModelDiagram.sentence m rho p) :=
  DirectRTheorem7.Theorem7.effective_deduction _
    (proj1 (ModelDiagram.fixed_level_diagram m rho p) h).

Definition refutation_witness m rho p
    (h : ~ HSetoidSemantics.hs_formula_denote (FiniteModel.model m) rho p) :
    witness (DirectRFunctionalSyntax.FunctionalSyntax.neg (ModelDiagram.sentence m rho p)) :=
  DirectRTheorem7.Theorem7.effective_deduction _
    (proj2 (ModelDiagram.fixed_level_diagram m rho p) h).

Definition accepted_axiom_witness m rho tag p
    (height : FiniteModel.tag_height tag <= m)
    (ok : Theories.axiom_formula Theories.THFinite tag = Some p) :
    witness (ModelDiagram.sentence m rho p) :=
  truth_witness m rho p (FiniteModel.axiom_valid m tag p height ok rho).

Definition base_theorem_witness m rho p (d : Theories.Provable Theories.TH p) :
    witness (ModelDiagram.sentence m rho p) :=
  truth_witness m rho p
    (HSetoidSemantics.hs_provable_sound (FiniteModel.model m) (FiniteModel.base_model m) p d rho).

Definition base_packet_witness m rho (packet : ProofCode.proof_packet)
    (base : ProofCode.packet_theory packet = Theories.TH) (ok : ProofCode.check_packet packet = true) :
    witness (ModelDiagram.sentence m rho (ProofCode.packet_target packet)).
Proof.
  apply base_theorem_witness. unfold ProofCode.check_packet in ok. rewrite base in ok.
  exact (@Theories.object_checker_sound _ _ _ ok).
Defined.

Definition base_code_witness m rho p c (ok : ProofCode.check_code_for Theories.TH p c = true) :
    witness (ModelDiagram.sentence m rho p) :=
  base_theorem_witness m rho p (@ProofCode.code_checker_sound _ _ _ ok).

Definition finite_packet_witness d p (ok : Theories.check_proof Theories.THFinite d p = true) rho :
    witness (ModelDiagram.sentence (CodedFragments.proof_height d) rho p) :=
  truth_witness _ rho p (CodedFragments.packet_model d p ok rho).

Print Assumptions truth_witness.
Print Assumptions refutation_witness.
Print Assumptions accepted_axiom_witness.
Print Assumptions base_theorem_witness.
Print Assumptions base_packet_witness.
Print Assumptions base_code_witness.
Print Assumptions finite_packet_witness.
