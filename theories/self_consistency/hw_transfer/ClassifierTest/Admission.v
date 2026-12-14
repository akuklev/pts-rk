(** Admission gives a domain certificate in every individual observation.
    This supplies reflexivity at an arbitrary admitted presentation. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From ClassifierTest Require Observation.
Import ListNotations CommonCodes Core.
Module D := Observation.D.

(** Only the proof of admission needs a rank padding witness. Each padding
    type has the indicated exact rank and [point] inhabits the twelfth. *)
Local Fixpoint padding r :=
  match r with O => NSort 0 | S k => NArrow (padding k) (NSort 0) end.
Local Definition point := NLam 50 (padding 11) (NSort 0).
Local Definition pad := padding 12.
Local Definition raw := NClosed D.domain.
Local Definition admissible := [(30,raw); (32,D.good_at (NVar 30))].
Local Definition lifted u := NArrow pad (Observation.delta (D.fold_at u)).
Local Definition motive := NLam 40 raw (lifted (NVar 40)).
Local Definition initial := NLam 50 pad (NVar 100).
Local Definition unary := nlams [(40,raw); (42,lifted (NVar 40)); (50,pad)]
  (napps (NVar 101) [D.fold_at (NVar 40); NApp (NVar 42) (NVar 50)]).
Local Definition binary := nlams [(40,raw); (41,raw); (42,lifted (NVar 40));
  (43,lifted (NVar 41)); (50,pad)] (napps (NVar 102)
    [D.fold_at (NVar 40); NApp (NVar 42) (NVar 50);
     D.fold_at (NVar 41); NApp (NVar 43) (NVar 50)]).
Local Definition domain_certificate := napps (NVar 32) [motive;initial;unary;binary;point].
Definition at_all body := Π D.domain (Arrow (app (lift_closed D.good) V0) body).
Definition diagonal rel := at_all (app (app (lift_closed rel) V0) V0).
Definition prove law := nlams admissible (nlams Observation.algebra
  (napps (NVar law) [D.fold_at (NVar 30); domain_certificate])).
Definition reflexive := close (prove 103) eq_refl.
Definition contained := close (prove 113) eq_refl.
Theorem equality_reflexive : Typed ε reflexive (diagonal Observation.equality).
Proof. RkCheck.certify_with 256. Qed.
Theorem containment_reflexive : Typed ε contained (diagonal Observation.containment).
Proof. RkCheck.certify_with 256. Qed.

(** Kristiansen–Murwanashyaka, §2, the displayed R-minus numerals. *)
Fixpoint numeral_tree n : Observation.tree :=
  match n with
  | O => Observation.pair Observation.leaf Observation.leaf
  | S k => Observation.pair (numeral_tree k) Observation.leaf
  end.
Definition numeral n := Observation.present (numeral_tree n).
Print Assumptions equality_reflexive.
Print Assumptions containment_reflexive.
