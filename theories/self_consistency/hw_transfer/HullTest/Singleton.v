(** The hull of [singleton empty] contains the object itself and its empty child. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From ClassifierTest Require Observation Admission.
Import ListNotations CommonCodes Core.
Module D := Observation.D.

Definition specimen := D.Singleton D.Empty.
Definition target := D.encode specimen.
Definition raw := NClosed D.domain.
Definition empty := NClosed D.empty.
Definition one := NClosed target.
Definition x := NVar 30.
Definition eq_at u v := napps (NClosed Observation.equality) [u;v].
Definition sub_at u v := napps (NClosed Observation.containment) [u;v].
Definition neg u := NArrow u nBottom.
Definition either U V := NArrow (neg U) (NArrow (neg V) nBottom).
Definition hull u := either (eq_at u one) (eq_at u empty).
Definition variables := [(30,raw);(32,D.good_at x)].
Definition laws := map (fun fld => NVar (fst fld)) Observation.algebra.
Definition disj_to_sub := close (npis variables (NArrow (hull x) (sub_at x one))) eq_refl.
Definition sub_to_disj := close (npis variables (NArrow (sub_at x one) (hull x))) eq_refl.
Definition iff_type := close (npis variables (neg (NArrow (NArrow (sub_at x one) (hull x))
  (NArrow (NArrow (hull x) (sub_at x one)) nBottom)))) eq_refl.
Definition call n args := napps (NVar n) args.
Definition ev := D.fold_at x.
Definition a := NVar 1.
Definition fa := Observation.single a.
Definition da := NVar 100.
Definition df := call 101 [a;da].
Definition dx := Admission.domain_certificate.
Definition refl u du := call 103 [u;du].
Definition contains_self := call 113 [fa;df].
Definition empty_proper := call 114 [a;da;a;da;call 113 [a;da]].
Definition contains_empty := call 115 [a;da;fa;df;empty_proper].
Definition transport u du initial := call 111
  [u;du;ev;dx;fa;df;fa;df;
   call 104 [ev;dx;u;du;napps (NVar 41) laws];refl fa df;initial].
Definition branch rep u du init := NLam 41 (eq_at x rep)
  (NApp (transport u du init) (NVar 42)).
Definition reverse := close (nlams variables (NLam 40 (hull x)
  (nlams Observation.algebra (NLam 42 (neg (napps (NVar 6) [ev;fa]))
    (call 40 [branch one fa df contains_self;branch empty a da contains_empty]))))) eq_refl.
Theorem reverse_typed : Typed ε reverse disj_to_sub.
Proof. RkCheck.certify_with 256. Qed.
Theorem target_admitted : Typed ε (D.admission specimen) (app D.good target).
Proof. exact (D.admission_typed specimen). Qed.
Print Assumptions reverse_typed.
Print Assumptions target_admitted.
