From Stdlib Require Import Lists.List.
From Hw Require Hilbert Theories ProofCode FullNATInterpretation CertifiedProofSearch CertifiedForwardTranslation.
From PTSHw Require HWFormulaC.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From ModelChoice Require Virtual Choice.
From ModelPacking Require Registers.
From SelectedModel Require Statement.
From TableHierarchy Require Language.
From HRealization Require HInterpretCertificate.
From UniformTarget Require Actual.
From Algebraic Require Admission Actual.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation target := (FullNATInterpretation.full_nat_translation 0 HWFormulaC.encoded_C).

Lemma same_packet (dne:forall P:Prop, ~~P -> P) :
 exists out:CertifiedProofSearch.CheckedFamily Theories.TH (fun _=>target),
 CertifiedProofSearch.checked_margin out = 0 /\
 Theories.check_proof Theories.TH (Hilbert.certificate (CertifiedProofSearch.family_checked out)) target=true /\
 Theories.check_proof Theories.THFinite (Hilbert.certificate (CertifiedProofSearch.family_checked out)) target=true /\
 ProofCode.check_code_for Theories.TH target (CertifiedProofSearch.family_code out)=true.
Proof.
 destruct (UniformTarget.Actual.checked dne []) as [out [_ [margin [lines encoded]]]].
 exists out; split; [exact margin|]. split; [exact lines|]. split; [|exact encoded].
 apply HInterpretCertificate.include_proof; exact lines.
Qed.

Lemma zero_margin (dne:forall P:Prop, ~~P -> P) :
 @derives 0 [] (implication (Virtual.stopped (Choice.law Admission.criterion 18))
   (Statement.assertion Admission.criterion 18
     (Registers.later (TableHierarchy.Language.sentence target)))).
Proof. exact (Algebraic.Actual.stopped dne). Qed.
Print Assumptions same_packet.
Print Assumptions zero_margin.
