(** The three constructors and the independent Good predicate of the
    Zermelo revision, equation [eq:good]. Named binders are assembled into
    the original annotated PTSrk.Syntax.Term nat 0 before type checking. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
Import ListNotations CommonCodes Core.

Module WFDomain.
Local Abbreviation X := (NVar 0).
Local Abbreviation x := (NVar 4).
Local Abbreviation y := (NVar 5).

(** X, the empty value, the singleton action and the union action. *)
Definition algebra := [(0, NSort 1); (1, X); (2, NArrow X X);
  (3, NArrow X (NArrow X X))].
Definition domain := close (npis algebra X) eq_refl.
Definition empty := close (nlams algebra (NVar 1)) eq_refl.
Definition fold_at t := napps t [X; NVar 1; NVar 2; NVar 3].
Definition singleton := close (NLam 4 (NClosed domain)
  (nlams algebra (NApp (NVar 2) (fold_at x)))) eq_refl.
Definition union := close (nlams [(4, NClosed domain); (5, NClosed domain)]
  (nlams algebra (napps (NVar 3) [fold_at x; fold_at y]))) eq_refl.

(** The motive Q and its three closure methods. *)
Definition at_motive := NApp (NVar 6).
Definition singleton_at := NApp (NClosed singleton).
Definition union_at a b := napps (NClosed union) [a; b].
Definition methods :=
  [(6, NArrow (NClosed domain) (NSort 13));
   (7, at_motive (NClosed empty));
   (8, NPi 4 (NClosed domain) (NArrow (at_motive x) (at_motive (singleton_at x))));
   (9, npis [(4, NClosed domain); (5, NClosed domain)]
     (NArrow (at_motive x) (NArrow (at_motive y) (at_motive (union_at x y)))))].
Definition good := close (NLam 4 (NClosed domain) (npis methods (at_motive x))) eq_refl.
Definition good_at := NApp (NClosed good).
Definition specialize_method h := napps h [NVar 6; NVar 7; NVar 8; NVar 9].

Definition empty_admission := close (nlams methods (NVar 7)) eq_refl.
Definition singleton_inputs := [(4, NClosed domain); (10, good_at x)].
Definition singleton_admission := close (nlams singleton_inputs
  (nlams methods (napps (NVar 8) [x; specialize_method (NVar 10)]))) eq_refl.
Definition union_inputs := [(4, NClosed domain); (5, NClosed domain);
  (10, good_at x); (11, good_at y)].
Definition union_admission := close (nlams union_inputs (nlams methods
  (napps (NVar 9) [x; y; specialize_method (NVar 10); specialize_method (NVar 11)])))
  eq_refl.

Theorem domain_formation : Typed ε domain (𝓤 3).
Proof. RkCheck.certify_with 256. Qed.
Theorem empty_typed : Typed ε empty domain.
Proof. RkCheck.certify_with 256. Qed.
Theorem singleton_typed : Typed ε singleton (Arrow domain domain).
Proof. RkCheck.certify_with 256. Qed.
Theorem union_typed : Typed ε union (Arrow domain (Arrow domain domain)).
Proof. RkCheck.certify_with 256. Qed.

Theorem good_formation : Typed ε good (Arrow domain (𝓤 15)).
Proof. RkCheck.certify_with 256. Qed.
Theorem empty_admitted : Typed ε empty_admission (app good empty).
Proof. RkCheck.certify_with 256. Qed.
Theorem singleton_admitted : Typed ε singleton_admission
  (close (npis singleton_inputs (good_at (singleton_at x))) eq_refl).
Proof. RkCheck.certify_with 256. Qed.
Theorem union_admitted : Typed ε union_admission
  (close (npis union_inputs (good_at (union_at x y))) eq_refl).
Proof. RkCheck.certify_with 256. Qed.

Inductive expression := Empty | Singleton (a : expression) | Union (a b : expression).
Fixpoint encode t : Term nat 0 :=
  match t with
  | Empty => empty
  | Singleton a => app singleton (encode a)
  | Union a b => app (app union (encode a)) (encode b)
  end.

Theorem encode_typed t : Typed ε (encode t) domain.
Proof.
  induction t; cbn [encode].
  - exact empty_typed.
  - eapply Structural.arrow_application; [exact singleton_typed|assumption].
  - eapply Structural.arrow_application; [|exact IHt2].
    eapply Structural.arrow_application; [exact union_typed|exact IHt1].
Qed.

Fixpoint admission t : Term nat 0 :=
  match t with
  | Empty => empty_admission
  | Singleton a => app (app singleton_admission (encode a)) (admission a)
  | Union a b => app (app (app (app union_admission (encode a)) (encode b))
                    (admission a)) (admission b)
  end.

Theorem admission_typed t : Typed ε (admission t) (app good (encode t)).
Proof.
  induction t as [|a IHa|a IHa b IHb]; cbn [encode admission].
  - exact empty_admitted.
  - pose proof singleton_admitted as H.
    change (Typed ε singleton_admission
      (Π domain (Arrow (app (lift_closed good) V0)
        (app (lift_closed good) (app (lift_closed singleton) V0))))) in H.
    pose proof (tApp H (encode_typed a)) as Ha.
    Structural.structural_substitution_in Ha.
    exact (Structural.arrow_application _ _ _ _ _ Ha IHa).
  - pose proof union_admitted as H.
    change (Typed ε union_admission (Π domain (Π (lift_closed domain)
      (Arrow (app (lift_closed good) (var (fsucc fzero)))
      (Arrow (app (lift_closed good) V0) (app (lift_closed good)
        (app (app (lift_closed union) (var (fsucc fzero))) V0))))))) in H.
    pose proof (tApp H (encode_typed a)) as Ha.
    Structural.structural_substitution_in Ha.
    pose proof (tApp Ha (encode_typed b)) as Hab.
    Structural.structural_substitution_in Hab.
    exact (Structural.arrow_application _ _ _ _ _
      (Structural.arrow_application _ _ _ _ _ Hab IHa) IHb).
Qed.
End WFDomain.

Print Assumptions WFDomain.domain_formation.
Print Assumptions WFDomain.empty_typed.
Print Assumptions WFDomain.singleton_typed.
Print Assumptions WFDomain.union_typed.
Print Assumptions WFDomain.good_formation.
Print Assumptions WFDomain.empty_admitted.
Print Assumptions WFDomain.singleton_admitted.
Print Assumptions WFDomain.union_admitted.
Print Assumptions WFDomain.encode_typed.
Print Assumptions WFDomain.admission_typed.
