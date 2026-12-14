(** An existential block followed by a polynomial equation supplies an actual
    closed rank-nine graph. Number binders range over the original Domain.
    The number of existential witnesses does not affect the rank. *)
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFirstOrder
 DirectRFunctionalTerms DirectRFunctionalBounded DirectRFunctionalFormulaLogic.
From Pi1Stages Require TowerMotive.
Import DirectRKernel.Core DirectRStructural.Structural DirectRCodes.Codes NegativeLogic.
Module F := DirectRFirstOrder.FirstOrder.
Unset Implicit Arguments.

Inductive equation : nat->Type :=
| equal {n} : F.term n -> F.term n -> equation n
| exists_number {n} : equation (S n) -> equation n.

Fixpoint rejection {k}(e:equation k) {n}(env:Fin k->Term nat n) : Term nat n :=
 match e in equation arity return (Fin arity->Term nat n)->Term nat n with
 | equal t u=>fun names=>Neg(EqAt(F.translate_term names t)(F.translate_term names u))
 | exists_number q=>fun names=>Π(lift_closed Domain)(rejection q(F.extend names))
 end env.
Lemma rejection_formed {k}(e:equation k) : forall n (G:Ctx nat n) env,
 (forall i,Typed G(env i)(lift_closed Domain))->Typed G(rejection e env)(𝓤 7).
Proof.
 induction e;intros arity G env names;cbn [rejection].
 - apply neg_formation,FunctionalBounded.equality_formation;apply FunctionalTerms.term_typed,names.
 - change (Typed G (Π(lift_closed Domain)(rejection e(F.extend env))) (𝓤(Nat.max (S 3) 7))).
   apply tPi;[apply FunctionalFormulaLogic.domain_in_context|]. apply IHe.
   intro i;dependent elimination i.
   + change (Typed (G & lift_closed Domain) V0 (lift_closed Domain)).
     rewrite lift_closed_shift;exact(tV (G & lift_closed Domain) fzero).
   + match goal with j : Fin _ |- _ => change (Typed (G & lift_closed Domain) (shift(env j)) (lift_closed Domain)) end.
     rewrite lift_closed_shift;apply weakening,names.
Qed.

(** Padding by an inhabited rank-eight type is logically reversible. *)
Definition padding := Arrow (Neg(EqAt Codes.zero Codes.zero)) (Neg(EqAt Codes.zero Codes.zero)).
Definition identity := lam (Neg(EqAt Codes.zero Codes.zero)) V0.
Lemma padding_formed : Typed ε padding (𝓤 8).
Proof. RkCheck.certify_with 2048. Qed.
Lemma padding_inhabited : Typed ε identity padding.
Proof. RkCheck.certify_with 2048. Qed.
Lemma padding_equivalence {n}(G:Ctx nat n) P :
 inhabited G(Arrow(lift_closed padding)P)<->inhabited G P.
Proof.
 split.
 - intros [t h];exists(app t(lift_closed identity));eapply arrow_application;[exact h|exact(lift_closed_typed G _ _ padding_inhabited)].
 - intros [t h];exists(lam(lift_closed padding)(shift t));refine(tLam (lift_closed_typed G _ _ padding_formed) _);apply weakening,h.
Qed.
Definition names : Fin 2 -> Term nat 2 := @PTSrk.Syntax.var nat 2.
Definition graph (e:equation 2) : Term nat 0 :=
 lam Domain(lam(lift_closed Domain)
  (Arrow(lift_closed padding)(Neg(rejection e names)))).
Theorem graph_typed e : Typed ε (graph e) TowerMotive.graph_type.
Proof.
 unfold graph,TowerMotive.graph_type,Arrow at 1.
 refine(tLam (FunctionalFormulaLogic.domain_in_context ε) _).
 refine(tLam (FunctionalFormulaLogic.domain_in_context _) _).
 apply arrow_formation with(a:=8)(b:=8);[exact(lift_closed_typed _ _ _ padding_formed)|].
 apply neg_formation,rejection_formed. intro i;dependent elimination i.
 - exact(tV ((ε & Domain) & lift_closed Domain) fzero).
 - match goal with j : Fin 1 |- _ => dependent elimination j end.
   + exact(tV ((ε & Domain) & lift_closed Domain) (fsucc fzero)).
   + match goal with j : Fin 0 |- _ => dependent elimination j end.
Qed.
Print Assumptions rejection_formed.
Print Assumptions padding_equivalence.
Print Assumptions graph_typed.
