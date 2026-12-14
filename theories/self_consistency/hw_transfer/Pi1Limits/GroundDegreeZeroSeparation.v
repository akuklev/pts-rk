(** One fixed two-point observation, reused at every positive numeral.
    Both orientations use the eight data and twenty-three concrete law
    terms; the ground-order argument is the original unnormalized term. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions.
From PTSrk.NormalizationComplexity Require Import RedexRanks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRProofs.
From Pi1Limits Require Import GroundDegree GroundDegreeArithmetic GroundDegreeStock
 GroundDegreeMarks GroundDegreeContext GroundDegreeObservation GroundDegreeBoundedRealizer.
Import Codes Foundations ListNotations.
Unset Implicit Arguments.

Definition head (reverse:bool) :=
 let x:=object_at (name 0)(name 1) in let z:=numerical 0 in let one:=numerical 1 in
 finish(lambda 0 obj (lambda 1 (seen(name 0)) (lambda 2 (order(num 1)(name 0))
 (lambda 3 (if reverse then equality(num 0)(name 0) else equality(name 0)(num 0))
 (call(closed(no_back 0))(transport_order one one x z (refl one)
    (if reverse then sym z x (name 3) else name 3) (name 2))))))).
Definition head_type (reverse:bool) : closed_term := Π Domain
 (Arrow (GAt V0) (Arrow (LeAt (lift_closed (numeral 1)) V0)
    (Neg(if reverse then EqAt (lift_closed zero) V0 else EqAt V0 (lift_closed zero))))).
Lemma head_typed r : Core.Typed ε (head r) (head_type r).
Proof. destruct r; RkCheck.certify_with 256. Qed.
Lemma head_bounded r : bounded ε (head r) 14.
Proof. apply (atom_sound 256 _ _ (head_type r)); [destruct r; vm_compute; reflexivity|apply head_typed]. Qed.

Definition separate reverse n := apps (head reverse)
 [numeral (S n);observed_numeral (S n);Kernel.ground_order_proof 1 (S n)].
Definition target reverse n := if reverse:bool then R3 0 (S n) else R3 (S n) 0.
Theorem typed reverse n : Core.Typed ε (separate reverse n) (target reverse n).
Proof.
 pose proof (tApp (head_typed reverse) (numeral_typed (S n))) as H.
 unfold head_type in H. rewrite !subst_arrow in H. unfold Neg,EqAt,LeAt,GAt in H.
 destruct reverse; rewrite !subst_arrow, !subst_app, !subst_closed, !subst_V0, !lift_closed_zero in H;
 exact (arrow_application _ _ _ _ _
   (arrow_application _ _ _ _ _ H (observed_numeral_typed (S n))) (Kernel.ground_order_typed 1 (S n) ltac:(lia))).
Qed.
Theorem raw reverse n : bounded ε (separate reverse n) 14.
Proof.
 pose proof (typed reverse n) as t.
 unfold separate,apps in *; cbn [fold_left] in *.
 destruct (app_inversion RankSorts _ _ _ t) as (A & B & fn & arg & conv).
 destruct (app_inversion RankSorts _ _ _ fn) as (C & D & f & u & e).
 destruct (app_inversion RankSorts _ _ _ f) as (E & F & hd & number & e').
 pose proof (application_bound stock 256 cap checked_stock) as stock_ok.
 eapply GroundDegreeContext.application; [constructor|exact t| |exact (proj2(stock_ok _ (order_tree 1 (S n)) _ arg))].
 eapply GroundDegreeContext.application; [constructor|exact fn| |exact (proj2(stock_ok _ (observations (S n)) _ u))].
 eapply GroundDegreeContext.application; [constructor|exact f|apply head_bounded|exact (proj2(stock_ok _ (numbers (S n)) _ number))].
Qed.
Corollary labels_at reverse n : exists m, labels ε (separate reverse n) m /\ lambda_max m<=14.
Proof. destruct (mark_original _ _ _ ltac:(constructor) (typed reverse n)) as [m lab].
 exists m; split; [exact lab|eapply label_bound; [exact lab|apply inside_live; exact (proj2(raw reverse n))]].
Qed.
Print Assumptions typed.
Print Assumptions labels_at.
