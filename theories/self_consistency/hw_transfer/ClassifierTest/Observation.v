(** The WF-minus terminal leg, Zermelo revision, eq:e and eq:s.
    Each guard and each of the eighteen laws is its own annotated binder. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From HRealization Require HInterpretWFDomain.
Import ListNotations CommonCodes Core.
Module D := HInterpretWFDomain.WFDomain.

Local Abbreviation X := (NVar 0).
Local Abbreviation a := (NVar 1).
Local Abbreviation x := (NVar 20).
Local Abbreviation y := (NVar 21).
Local Abbreviation z := (NVar 22).
Local Abbreviation x' := (NVar 23).
Local Abbreviation y' := (NVar 24).

Definition single u := NApp (NVar 2) u.
Definition join u v := napps (NVar 3) [u;v].
Definition delta := NApp (NVar 4).
Definition relation := NArrow X (NArrow X (NSort 1)).
Definition star i u v := NArrow (NArrow (napps (NVar i) [u;v]) nBottom) nBottom.
Local Abbreviation R := (star 5).
Local Abbreviation C := (star 6).
Local Abbreviation P := (star 7).

Definition guarded (names : list nat) body :=
  fold_right (fun i rest => NPi i X (NArrow (delta (NVar i)) rest)) body names.
Definition respects (q : named -> named -> named) :=
  guarded [20;23;21;24] (NArrow (R x x') (NArrow (R y y') (NArrow (q x y) (q x' y')))).
Definition algebra := D.algebra ++
  [(4, NArrow X (NSort 5)); (5, relation); (6, relation); (7, relation);
   (100, delta a);
   (101, guarded [20] (delta (single x)));
   (102, guarded [20;21] (delta (join x y)));
   (103, guarded [20] (R x x));
   (104, guarded [20;21] (NArrow (R x y) (R y x)));
   (105, guarded [20;21;22] (NArrow (R x y) (NArrow (R y z) (R x z))));
   (106, guarded [20;21] (NArrow (R x y) (R (single x) (single y))));
   (107, guarded [20;23;21;24] (NArrow (R x x') (NArrow (R y y') (R (join x y) (join x' y')))));
   (108, guarded [20;21;22] (R (join (join x y) z) (join x (join y z))));
   (109, guarded [20;21] (R (join x y) (join y x)));
   (110, guarded [20] (R (join x a) x));
   (111, respects C); (112, respects P);
   (113, guarded [20] (C x x));
   (114, guarded [20;21] (NArrow (C x y) (P x (single y))));
   (115, guarded [20;21] (NArrow (P x y) (C x y)));
   (116, guarded [20;21;22] (NArrow (P x y) (P x (join y z))));
   (117, guarded [20;21;22] (NArrow (P x z) (P x (join y z))))].

Definition operands := [(30,NClosed D.domain); (31,NClosed D.domain)].
Definition observed i := nlams operands (npis algebra
  (star i (D.fold_at (NVar 30)) (D.fold_at (NVar 31)))).
Definition equality := close (observed 5) eq_refl.
Definition containment := close (observed 6) eq_refl.
Definition positive := close (NLam 30 (NClosed D.domain)
  (npis algebra (delta (D.fold_at (NVar 30))))) eq_refl.

Theorem equality_formation : Typed ε equality (Arrow D.domain (Arrow D.domain (𝓤 7))).
Proof. RkCheck.certify_with 256. Qed.
Theorem containment_formation : Typed ε containment (Arrow D.domain (Arrow D.domain (𝓤 7))).
Proof. RkCheck.certify_with 256. Qed.
Theorem positive_formation : Typed ε positive (Arrow D.domain (𝓤 7)).
Proof. RkCheck.certify_with 256. Qed.

(** Section 4.1 and Proposition 5.3 of Sifnaios. The pairing term is
    right-associated, before using any observational associativity law. *)
Inductive tree := leaf | pair (left right : tree).
Fixpoint multiset (t : tree) : D.expression :=
  match t with
  | leaf => D.Empty
  | pair l r =>
      let left := D.Singleton (multiset l) in
      D.Union left (D.Union left (D.Singleton (multiset r)))
  end.
Definition present t := D.encode (multiset t).
Definition present_typed t : Typed ε (present t) D.domain := D.encode_typed _.
Definition present_admitted t : Typed ε (D.admission (multiset t)) (app D.good (present t)) :=
  D.admission_typed _.
Definition atom (rel : Term nat 0) l r := app (app rel (present l)) (present r).

Definition leaf_law (i : nat) := nlams algebra (napps (NVar i) [a; NVar 100]).
Theorem leaf_equal : Typed ε (close (leaf_law 103) eq_refl) (atom equality leaf leaf).
Proof. RkCheck.certify_with 256. Qed.
Theorem leaf_contained : Typed ε (close (leaf_law 113) eq_refl) (atom containment leaf leaf).
Proof. RkCheck.certify_with 256. Qed.

Print Assumptions equality_formation.
Print Assumptions containment_formation.
Print Assumptions positive_formation.
Print Assumptions present_typed.
Print Assumptions present_admitted.
Print Assumptions leaf_equal.
Print Assumptions leaf_contained.
