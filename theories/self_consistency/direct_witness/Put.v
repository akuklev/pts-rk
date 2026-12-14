(** Deliver the first-order specimen in the original U4 continuation.
    Use the U1-valued motive (U0 -> X) to fold a large carrier at X:U0. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier BranchingCarrier
 PositiveNormalizationNativeContinuation HeadConversionCheck.
From DirectWitness Require Import Example Retained Delayed Run Machine.
Import CommonCodes Core ListNotations.
Module Tree := BranchingCarrier.BranchingCarrier.
Module IC := InternalCarrier.InternalCarrier.
Module Cont := PositiveNormalizationNativeContinuation.PositiveNormalizationNativeContinuation.
Local Abbreviation v := NVar.
Definition box := nArrow (NSort 0) (v 20).
Definition leaf := NLam 90 (NSort 0) (v 21).
Definition join := nlams [(91,box);(92,box);(90,NSort 0)]
 (napps (v 22) [NApp (v 91) (NSort 0);NApp (v 92) (NSort 0)]).
Definition lower := close (nlams ((100,Tree.C)::Run.fields)
 (NApp (napps (v 100) ([box]++map (fun _=>leaf) IC.tags++[join])) (NSort 0))) eq_refl.
Lemma lower_typed : Typed ε lower (Arrow Tree.carrier Run.cell).
Proof. Retained.check_term. Qed.
Fixpoint embed x := match x with
 | tip=>StructuralCodes.Atom StructuralCodes.NZero
 | fork a b=>StructuralCodes.Pair (embed a) (embed b) end.
Definition fresh := embed (Delayed.encode (literal (app Specimen.outer (app Specimen.op Specimen.U)))).
Definition fibre := NLam 110 Tree.C (npis (Example.local_laws ++ Retained.answer)
 (nArrow (npis (Retained.data Example.E Example.depth (Retained.ap Example.fun2 Example.old1)
   (NApp (NClosed lower) (v 110)) (Retained.cut Example.X Example.old1)) (v 40)) (v 40))).
Definition fields := [(100,NClosed Example.result_type);(101,NSort 6);(102,Cont.K (v 101) fibre)].
Definition send := close (nlams fields
 (napps (v 102) [NClosed (Tree.quote fresh);NClosed (Tree.generation4 fresh);v 100])) eq_refl.
Definition send_type := close (npis fields (v 101)) eq_refl.
Lemma send_typed : Typed ε send send_type. Proof. Retained.check_term. Qed.
Definition delivered := app send Example.term.
Theorem delivered_typed : Typed ε delivered (subst (match send_type with Π _ b=>b | _=>𝓤 0 end) Example.term).
Proof. exact (tApp send_typed Example.checked). Qed.
Print Assumptions lower_typed.
Print Assumptions delivered_typed.
