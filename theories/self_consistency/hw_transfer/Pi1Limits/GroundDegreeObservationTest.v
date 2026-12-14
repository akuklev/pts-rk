From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegree GroundDegreeObservation.
Import Codes.
Example unequal : Core.Typed ε (neq 0 1) (R3 0 1).
Proof. RkCheck.certify_with 256. Qed.
Example unequal_raw : bounded ε (neq 0 1) 14.
Proof. apply (atom_sound 256 _ _ (R3 0 1)); [vm_compute; reflexivity|exact unequal]. Qed.
Print Assumptions unequal_raw.
