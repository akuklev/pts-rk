(** An arbitrary function on codes may inspect the code of its argument.
    Swapping the two literal universe codes suffices to refute the
    proposed total decoding to a body with one free source variable. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Ranks Typing DefEq.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier InternalCarrier.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectREval.
Import ListNotations CommonCodes Core.
Module Tree := BranchingCarrier.BranchingCarrier.
Module Tags := InternalCarrier.InternalCarrier.

Definition swap_leaf t :=
  match t with NZero => POne | POne => NZero | _ => t end.
Definition swap := close (NLam 0 Tree.C (nlams Tree.fields (napps (NVar 0)
  ([NVar 90] ++ map (fun t => NVar (100 + Tags.tag_number (swap_leaf t))) Tags.tags
   ++ [NVar 91])))) eq_refl.
Definition code_of_sort k := Tree.quote (encode_term (@𝓤 nat 0 k)).
Theorem swap_typed : Typed ε swap (Arrow Tree.carrier Tree.carrier).
Proof. RkCheck.certify_with 1024. Qed.
Theorem swap_zero : app swap (code_of_sort 0) =ᵝ code_of_sort 1.
Proof. apply (RkEval.convert_equal_sound 1024); vm_compute; reflexivity. Qed.
Theorem swap_one : app swap (code_of_sort 1) =ᵝ code_of_sort 0.
Proof. apply (RkEval.convert_equal_sound 1024); vm_compute; reflexivity. Qed.

Theorem no_literal_body (B : Term nat 1) :
  subst B (𝓤 0) = 𝓤 1 -> subst B (𝓤 1) <> 𝓤 0.
Proof.
  dependent elimination B as [𝓤 i | Π A B | var i | lam A b | app f a];
    cbn; try discriminate.
  - intros E. injection E as ->. discriminate.
  - dependent elimination i as [fzero | fsucc j]; [discriminate|inversion j].
Qed.
Print Assumptions swap_typed.
Print Assumptions swap_zero.
Print Assumptions swap_one.
Print Assumptions no_literal_body.
