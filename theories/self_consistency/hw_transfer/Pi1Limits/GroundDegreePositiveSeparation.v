(** Separate a fixed positive numeral from a genuinely varying larger one.
    The finite counter-observation occurs once; only the numeral, its
    observation, and the explicit ground order argument vary above it. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRProofs.
From Pi1Limits Require Import GroundDegree GroundDegreeArithmetic GroundDegreeStock GroundDegreeMarks
 GroundDegreeObservation GroundDegreeBoundedRealizer GroundDegreeShape GroundDegreeObserverRank
 GroundDegreeBoundedRank GroundDegreeRawFamilies GroundDegreeObservationSize GroundDegreeBoundedSizeLeaves.
Import ListNotations Codes Foundations.
Unset Implicit Arguments.

Definition head low (rev:bool) :=
 let x:=object_at(name 0)(name 1) in let z:=numerical low in let t:=threshold low in
 finish(lambda 0 obj(lambda 1 (seen(name 0))(lambda 2 (order(num(S low))(name 0))
 (lambda 3 (if rev then equality(num low)(name 0) else equality(name 0)(num low))
 (call(closed(no_back low))(transport_order t t x z (refl t)
     (if rev then sym z x (name 3) else name 3)(name 2))))))).
Definition classifier low (rev:bool):closed_term:=Π Domain
 (Arrow(GAt V0)(Arrow(LeAt(lift_closed(numeral(S low))) V0)
    (Neg(if rev then EqAt(lift_closed(numeral low))V0 else EqAt V0(lift_closed(numeral low)))))).
Definition separate low rev high := apps(head low rev)
 [numeral high;Kernel.observed_numeral high;Kernel.ground_order_proof(S low)high].
Definition target low (rev:bool) high := if rev then R3 low high else R3 high low.
Lemma head_stamp low rev : stamp(head low rev)<=17.
Proof. unfold head;apply Nat.le_trans with(m:=17);[|lia].
 eapply Nat.le_trans;[apply finished|]. destruct rev;cbv beta iota zeta;
 cbv beta iota zeta delta [grade invoke spine fold_left List.app num obs GroundDegreeBoundedRealizer.fields GroundDegreeBoundedRealizer.observed
 term_of numerical threshold obj equality order seen refl sym transport_order].
 all: repeat lazymatch goal with
 | |-Nat.max _ _<=_=>apply Nat.max_lub
 | |-S _<=S _=>apply le_n_S
 | |-stamp(no_back _)<=_=>eapply Nat.le_trans;[apply upper_order|lia]
 | |-stamp(numeral _)<=_=>eapply Nat.le_trans;[apply numeral_grade|lia]
 | |-stamp(Kernel.observed_numeral _)<=_=>eapply Nat.le_trans;[apply arithmetic,observations|lia]
 | |-stamp ?t<=_=>is_ground t;vm_compute;lia
 | _=>lia end.
Qed.
Lemma known low rev: low<=2 -> Core.Typed ε(head low rev)(classifier low rev).
Proof. intro h;destruct low as [|[|[|k]]];try lia;destruct rev;RkCheck.certify_with 256. Qed.
Lemma apply_at low rev high : S low<=high -> Core.Typed ε(head low rev)(classifier low rev) ->
 certified (separate low rev high)(target low rev high)35.
Proof.
 intros gt hd;apply(read _ _ 17).
 - unfold separate,apps;cbn [fold_left stamp]. pose proof(head_stamp low rev).
   pose proof(numeral_grade high).
   pose proof(arithmetic _ (observations high));pose proof(arithmetic _ (order_tree (S low)high));lia.
 - pose proof (Core.tApp hd (numeral_typed high)) as got;unfold classifier in got.
   rewrite !subst_arrow in got;unfold Neg,EqAt,LeAt,GAt in got.
   destruct rev;rewrite !subst_arrow,!subst_app,!subst_closed,!subst_V0,!lift_closed_zero in got;
   exact(arrow_application _ _ _ _ _ (arrow_application _ _ _ _ _ got (observed_numeral_typed high))
     (Kernel.ground_order_typed (S low) high gt)).
Qed.
Theorem first_two low rev high : low<=2 ->low<high ->
 certified (separate low rev high)(target low rev high)35.
Proof. intros bound gt;apply apply_at;[exact gt|apply known,bound]. Qed.
Lemma size low rev high : low<high ->
 nodes(separate low rev high)<=nodes(head low rev)+3+numerals high+observed high+sums high.
Proof. intro gt;unfold separate,apps;cbn [fold_left nodes];pose proof(numeral_bound high high ltac:(lia)).
 pose proof(observed_bound high high ltac:(lia));pose proof(order_bound (S low) high high gt ltac:(lia));unfold sums;lia. Qed.
Print Assumptions first_two.
Print Assumptions size.
