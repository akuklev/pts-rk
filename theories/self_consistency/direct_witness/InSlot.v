(** Install the twice-used observation in the literal U4 invariant slot
    of the previously verified continuation, over its actual carrier. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import BranchingCarrier PositiveNormalizationNativeContinuation HeadConversionCheck.
From DirectWitness Require Import Branch.
Import CommonCodes Core ListNotations.
Module Tree := BranchingCarrier.BranchingCarrier.
Module Cont := PositiveNormalizationNativeContinuation.PositiveNormalizationNativeContinuation.
Local Abbreviation v := NVar.

(** Branch uses name 0 solely for its free code carrier. All bound fields in
    the following types have other names. Closed terms have their own scope. *)
Fixpoint on_carrier t := match t with
 | NVar 0 => Tree.C | NVar i => v i | NSort i => NSort i | NClosed s => NClosed s
 | NPi i a b => NPi i (on_carrier a) (on_carrier b)
 | NLam i a b => NLam i (on_carrier a) (on_carrier b)
 | NArrow a b => NArrow (on_carrier a) (on_carrier b)
 | NApp a b => NApp (on_carrier a) (on_carrier b)
 end.
Definition interface := tl Branch.syntax_fields ++ Branch.algebra ++ Branch.inputs ++ Branch.outer.
Definition fields := map (fun it=>(fst it,on_carrier (snd it))) interface.
Definition classifier := NApp (v 50) (Branch.ap Branch.f Branch.u).
Definition fibre := NLam 111 Tree.C
  (Branch.result Branch.last_old (v 111) (Branch.ty (v 111) classifier)).
Definition evidence := napps (NClosed Branch.twice) (Tree.C :: map (fun it=>v (fst it)) interface).
Definition receive := fields ++ [(100,NSort 6);(101,Tree.G Branch.last_new);
  (102,Cont.K (v 100) fibre)].
Definition send := close (nlams receive (napps (v 102) [Branch.last_new;v 101;evidence])) eq_refl.
Definition send_type := close (npis receive (v 100)) eq_refl.
Theorem send_typed : Typed ε send send_type.
Proof.
 eapply (HeadConversionCheck.infer_from_sorted 512); [constructor|
   eapply (HeadConversionCheck.infer_sound 512); [constructor|vm_compute; reflexivity]
   |vm_compute; reflexivity].
Qed.
Print Assumptions send_typed.
