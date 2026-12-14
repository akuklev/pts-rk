(** The two-point test for zero versus a successor works on a symbolic
    predecessor. Choose an intensionally constant successor, including in
    the types of its laws, so its value is independent of the tested term. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRCheck DirectRFiniteTables.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegreeObservation FixedDegreeEmitElementary FixedDegreeEmitGround FixedDegreeEmitPort FixedDegreeQuoteCodec.
Import ListNotations Codes GroundDegreeObservation.

Definition one_after_anything : expr := lambda 40 (carrier 2) (at_point 2 1).
Fixpoint constant_successor (template : expr) : expr :=
 match template with
 | closed t => if term_dec t (FiniteTables.capped_successor 2) then one_after_anything else closed t
 | name i => name i
 | call a b => call (constant_successor a) (constant_successor b)
 | lambda i a b => lambda i (constant_successor a) (constant_successor b)
 | arrow a b => arrow (constant_successor a) (constant_successor b)
 end.
Definition witness (reverse:bool) :=
 let z := closed zero in
 let sx := call (closed successor) (name 32) in
 let xy := if reverse then [sx;z] else [z;sx] in
 finish (lambda 32 (closed Domain)
   (lambda 15 (spine xy (closed Equality))
     (call (spine (map constant_successor (observation 2)) (name 15))
       (closed top_proof)))).
Definition classifier (reverse:bool) : Term nat 1 :=
 let sx := Syntax.app (lift_closed successor) V0 in
 let z := lift_closed zero in
 Neg (if reverse then EqAt sx z else EqAt z sx).

Lemma original_left : Core.Typed ε (witness false) (Π Domain (classifier false)).
Proof. RkCheck.certify_with 256. Qed.
Lemma original_right : Core.Typed ε (witness true) (Π Domain (classifier true)).
Proof. RkCheck.certify_with 256. Qed.
Definition operator rev := FixedDegreeEmitPort.select (witness rev) (classifier rev)
 (match rev as v return Core.Typed ε (witness v) (Π Domain (classifier v)) with
 | true => original_right | false => original_left end).
Definition from_numeral rev := @FixedDegreeEmitUnary.source _ _ (operator rev).
Print Assumptions original_left.
Print Assumptions from_numeral.

(** Standard specialization pins the native classifier of the same operator
    to the literal two R axiom families. *)
Lemma numeral_instance rev i : Syntax.subst (classifier rev) (Codes.numeral i) =
 if rev then Codes.R3 (S i) 0 else Codes.R3 0 (S i).
Proof.
 destruct rev;unfold classifier, R3, Neg, EqAt;
 rewrite Structural.subst_arrow, !Structural.subst_app, !Structural.subst_closed, Structural.subst_V0;
 cbn [Codes.numeral];rewrite ?Structural.lift_closed_zero;reflexivity.
Qed.
Definition room_bound rev := FixedDegreeEmitElementary.operator_bound _ _ (operator rev).
Print Assumptions numeral_instance.
Print Assumptions room_bound.
