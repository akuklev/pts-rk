(** Apply the stopped interpretation to the actual zero-margin Hw certificate
    obtained from the closed Step 2 deduction. *)
From Stdlib Require Import Lists.List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories ProofCode FullNATInterpretation CertifiedProofSearch CertifiedForwardTranslation.
From PTSHw Require HWFormulaC.
From UniformTarget Require Actual.
From HRealization Require HInterpretCertificate.
From Algebraic Require Complete Selection.
Import ListNotations FirstOrder FunctionalSyntax.
Definition target := FullNATInterpretation.full_nat_translation 0 HWFormulaC.encoded_C.
Theorem stopped (classic:forall P:Prop,~~P->P) :
 @derives 0 [] (implication Selection.stopped(Selection.sentence target)).
Proof.
 destruct(UniformTarget.Actual.checked classic [])as[out [_ [_ [lines code]]]].
 eapply Complete.from_lines;apply HInterpretCertificate.include_proof;exact lines.
Qed.
Print Assumptions stopped.
