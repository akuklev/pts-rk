(** Structural induction at the observation rank, indexed by the same low
    binary tree. Every data tree has a generator, independently of typing. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run Machine Retained.
Import Core CommonCodes Structural ListNotations.
Local Abbreviation v := NVar.
Local Abbreviation C := Run.C.
Local Abbreviation atP := (NApp (v 10)).
Definition fields := [(10,nArrow C (NSort 4));(11,atP (NClosed Run.empty));
 (12,npis [(0,C);(1,C)] (nArrow (atP (v 0)) (nArrow (atP (v 1))
   (atP (Run.nodeN (v 0) (v 1))))))].
Definition family := close (NLam 20 C (npis fields (atP (v 20)))) eq_refl.
Definition gen x := NApp (NClosed family) x.
Definition leaf := close (nlams fields (v 11)) eq_refl.
Definition args := map v [10;11;12].
Definition branch := close (nlams ([(20,C);(21,C);(22,gen (v 20));(23,gen (v 21))]++fields)
 (napps (v 12) [v 20;v 21;napps (v 22) args;napps (v 23) args])) eq_refl.
Definition G {n} (x:Term nat n) := app (lift_closed family) x.
Definition branch_type := Π Run.cell (Π (lift_closed Run.cell)
 (Arrow (G (var (fsucc fzero))) (Arrow (G (var fzero))
   (G (Run.combine (var (fsucc fzero)) (var fzero)))))).
Lemma family_sorted : Typed ε family (Arrow Run.cell (𝓤 6)).
Proof. Retained.check_term. Qed.
Lemma leaf_typed : Typed ε leaf (G Run.empty).
Proof. Retained.check_term. Qed.
Lemma branch_typed : Typed ε branch branch_type.
Proof. Retained.check_term. Qed.
Lemma instantiate x y gx gy : Typed ε x Run.cell -> Typed ε y Run.cell ->
 Typed ε gx (G x) -> Typed ε gy (G y) ->
 Typed ε (app (app (app (app branch x) y) gx) gy) (G (Run.combine x y)).
Proof.
 intros X Y HX HY. pose proof (tApp branch_typed X) as P.
 unfold branch_type,G,Run.combine in P. structural_substitution_in P.
 pose proof (tApp P Y) as Q. structural_substitution_in Q.
 eapply arrow_application; [eapply arrow_application; [exact Q|exact HX]|exact HY].
Qed.
Fixpoint provide t := match t with
 | tip=>leaf | fork l r=>app (app (app (app branch (Run.quote l)) (Run.quote r)) (provide l)) (provide r)
 end.
Theorem provided t : Typed ε (provide t) (G (Run.quote t)).
Proof. induction t; cbn [provide Run.quote]; [apply leaf_typed|apply instantiate; auto using Run.quote_typed]. Qed.
Print Assumptions family_sorted.
Print Assumptions provided.
