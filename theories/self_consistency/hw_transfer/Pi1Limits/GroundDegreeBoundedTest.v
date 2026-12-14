From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegree GroundDegreeBoundedRealizer.
Import Codes.
Example first : Core.Typed ε (bounded_term 0) (R4 0).
Proof. RkCheck.certify_with 256. Qed.
Example second : Core.Typed ε (bounded_term 1) (R4 1).
Proof. RkCheck.certify_with 256. Qed.
Example second_labels : bounded ε (bounded_term 1) 14.
Proof. apply (atom_sound 256 _ _ (R4 1)); [vm_compute; reflexivity|exact second]. Qed.
Print Assumptions first.
Print Assumptions second_labels.
