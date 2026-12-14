From Stdlib Require Import Lists.List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Hilbert Theories ProofCode.
From Algebraic Require Admission Domain Selection Lines Complete.
From SupplementAudit Require Shared.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Module T := Hw.Theories.

Local Abbreviation bad := (H.Fn0 0).
Local Abbreviation p := (H.Eq (H.Var 2) (H.Var 2)).
Local Abbreviation q := (H.Eq (H.Var 1) (H.Var 1)).
Local Abbreviation inst := (H.Imp (H.All p) q).
Definition chain i j g : Hilbert.proof_data T.axiom_tag :=
 [Hilbert.Line p (Hilbert.Ax (T.LEqRefl (H.Var 2)));
  Hilbert.Line (H.All p) (Hilbert.Gen 0);
  Hilbert.Line inst (Hilbert.Ax (T.LInstantiate p bad));
  Hilbert.Line q (Hilbert.MP i j);
  Hilbert.Line (H.All q) (Hilbert.Gen g)].

Lemma dead_term_and_live_term :
 T.term_wf T.THFinite bad=false /\
 T.axiom_formula T.THFinite (T.LInstantiate p bad)=Some inst /\
 T.axiom_formula T.THFinite (T.LInstantiate (H.Eq (H.Var 0) (H.Var 2)) bad)=None.
Proof. repeat split; reflexivity. Qed.

Lemma original_line_indices :
 T.check_proof T.THFinite (chain 2 1 3) (H.All q)=true /\
 T.check_proof T.THFinite (chain 1 2 3) (H.All q)=false /\
 T.check_proof T.THFinite (chain 2 1 4) (H.All q)=false /\
 ProofCode.check_code_for T.THFinite (H.All q) (ProofCode.encode_packet_code
   (ProofCode.Packet T.THFinite (H.All q) (chain 2 1 3)))=true /\
 @derives 0 [] (implication Selection.stopped (Selection.sentence (H.All q))).
Proof.
 split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
 - rewrite ProofCode.check_code_encode; reflexivity.
 - exact (Complete.from_lines (chain 2 1 3) (H.All q) eq_refl).
Qed.

Lemma live_chain {n} G (b:term n) xs (choice:Admission.report G b xs) :
 Lines.valid (Domain.world G xs) (H.All q).
Proof. exact (Shared.open_checked G b xs choice (chain 2 1 3) (H.All q) eq_refl). Qed.

Local Abbreviation left_term := (T.vh (T.vh (H.Var 3))).
Local Abbreviation right_term := (T.vh (H.Var 1)).
Local Abbreviation under_all := (H.All (T.mem (H.Var 1) (H.Var 2))).
Local Abbreviation instance := (H.Imp (H.All under_all)
 (H.All (T.mem (T.vh (T.vh (H.Var 4))) (H.Var 1)))).

Lemma used_argument {n} G (b:term n) xs (choice:Admission.report G b xs) :
 T.axiom_formula T.THFinite (T.LInstantiate under_all left_term)=Some instance /\
 Lines.valid (Domain.world G xs) instance.
Proof.
 split; [reflexivity|].
 exact (Shared.all_tags n G b xs choice (T.LInstantiate under_all left_term) instance eq_refl).
Qed.

Local Abbreviation ext := (T.extensionality_formula left_term right_term).
Local Abbreviation hier := (T.hierarchy_formula right_term left_term).
Local Abbreviation pred := (T.mem (H.Var 0) (T.vh (H.Var 2))).
Local Abbreviation sep := (T.separation_formula left_term pred).
Lemma actual_families {n} G (b:term n) xs (choice:Admission.report G b xs) k :
 Lines.valid (Domain.world G xs) ext /\ Lines.valid (Domain.world G xs) hier /\
 Lines.valid (Domain.world G xs) sep /\
 Lines.valid (Domain.world G xs) (H.Ex (T.numeral k)).
Proof.
 split; [exact (Shared.all_tags n G b xs choice (T.HExt left_term right_term) ext eq_refl)|].
 split; [exact (Shared.all_tags n G b xs choice (T.HV right_term left_term) hier eq_refl)|].
 split; [exact (Shared.all_tags n G b xs choice (T.HSep left_term pred) sep eq_refl)|].
 exact (Shared.all_tags n G b xs choice (T.HNumeral k) _ (T.numeral_axiom_accepted k)).
Qed.

Print Assumptions dead_term_and_live_term.
Print Assumptions original_line_indices.
Print Assumptions live_chain.
Print Assumptions used_argument.
Print Assumptions actual_families.
