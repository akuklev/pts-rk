(** Both guarded implications and their classical conjunction at [singleton empty]. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From ClassifierTest Require Observation Admission.
From HullTest Require Singleton Table Reconstruction.
Import ListNotations CommonCodes Core.
Module D := Observation.D.
Local Notation x := Singleton.x.
Local Notation call := Singleton.call.
Definition classify_containment := NLam 252 Table.F (Singleton.neg (Singleton.neg
  (napps (Table.tab Table.has) [NVar 252;Table.pt 1]))).
Definition overflow := nlams (Reconstruction.evidence x 2 210)
  (napps (NVar 210) [classify_containment;call 301 [x;NVar 40];Table.ident]).
Definition found i refuse := nlams (Reconstruction.evidence x i 210) (call refuse [NVar 212]).
Definition eliminate := close (nlams ([(300,NClosed Reconstruction.choice_type);(301,NClosed Table.observe_type)]
    ++ Singleton.variables ++ [(40,Singleton.sub_at x Singleton.one);
      (41,Singleton.neg (Singleton.eq_at x Singleton.one));
      (42,Singleton.neg (Singleton.eq_at x Singleton.empty))])
    (call 300 [x;NVar 32;found 0 42;found 1 41;overflow])) eq_refl.
Definition forward := app (app eliminate Reconstruction.choose) Table.observe.
Theorem forward_typed : Typed ε forward Singleton.sub_to_disj.
Proof.
  assert (alg : Typed ε eliminate (Arrow Reconstruction.choice_type
                 (Arrow Table.observe_type Singleton.sub_to_disj))) by RkCheck.certify_with 256.
  unfold forward. eapply Structural.arrow_application; [|exact Table.observe_typed].
  eapply Structural.arrow_application; [exact alg|exact Reconstruction.choose_typed].
Qed.
Definition both := close (nlams ([(300,NClosed Singleton.sub_to_disj);(301,NClosed Singleton.disj_to_sub)]
    ++ Singleton.variables ++ [(40,NArrow (NArrow (Singleton.sub_at x Singleton.one) (Singleton.hull x))
             (NArrow (NArrow (Singleton.hull x) (Singleton.sub_at x Singleton.one)) nBottom))])
    (call 40 [call 300 [x;NVar 32];call 301 [x;NVar 32]])) eq_refl.
Definition witness := app (app both forward) Singleton.reverse.
Definition S_at {n} (u : Term nat n) :=
  app (app (lift_closed Observation.containment) u) (lift_closed Singleton.target).
Definition E_at {n} (u : Term nat n) (v : Term nat 0) :=
  app (app (lift_closed Observation.equality) u) (lift_closed v).
Definition hull_at {n} (u : Term nat n) := FlatOr [E_at u Singleton.target; E_at u D.empty].
Definition biconditional {n} (u : Term nat n) :=
  Conj (Arrow (S_at u) (hull_at u)) (Arrow (hull_at u) (S_at u)).
Theorem guarded_w2 : Typed ε witness (Admission.at_all (biconditional V0)).
Proof.
  assert (shape : Admission.at_all (biconditional V0) = Singleton.iff_type)
    by (vm_compute; reflexivity).
  rewrite shape.
  assert (intro : Typed ε both (Arrow Singleton.sub_to_disj
    (Arrow Singleton.disj_to_sub Singleton.iff_type))) by RkCheck.certify_with 256.
  unfold witness. eapply Structural.arrow_application; [|exact Singleton.reverse_typed].
  eapply Structural.arrow_application; [exact intro|exact forward_typed].
Qed.
Print Assumptions forward_typed.
Print Assumptions guarded_w2.

(** The second disjunct denotes a genuinely different, proper descendant. *)
Definition proper_type := close (npis Observation.algebra
  (Observation.star 7 (D.fold_at Singleton.empty) (D.fold_at Singleton.one))) eq_refl.
Definition proper_child := close (nlams Observation.algebra Singleton.empty_proper) eq_refl.
Theorem proper_child_typed : Typed ε proper_child proper_type.
Proof. RkCheck.certify_with 256. Qed.
Definition separate := close (NLam 40 (Singleton.eq_at Singleton.empty Singleton.one)
  (napps (NVar 40) (Table.data ++ Table.laws ++ [Table.ident]))) ltac:(vm_compute; reflexivity).
Theorem child_distinct : Typed ε separate (Neg (E_at D.empty Singleton.target)).
Proof. RkCheck.certify_with 256. Qed.
Print Assumptions proper_child_typed.
Print Assumptions child_distinct.
