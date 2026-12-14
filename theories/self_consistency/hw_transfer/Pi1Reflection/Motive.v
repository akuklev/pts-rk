(** A literal rank-ten specialization of the functional interpretation's Good.
    B is a parameter. The product in the resulting motive quantifies over
    the entire Domain; it has no upper-bound premise on y. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFunctionalCases.
Import Codes Core Structural.
Definition binary := Arrow Domain (Arrow Domain (𝓤 10)).
Definition abstraction : Term nat 0 :=
 lam binary (lam (lift_closed Domain) (Π (lift_closed Domain)
     (app (app (shift(shift V0)) (shift V0)) V0))).
Lemma abstraction_typed :
 Typed ε abstraction (Arrow binary (Arrow Domain (𝓤 10))).
Proof. RkCheck.certify_with 2048. Qed.

Theorem use_at_good {n} (G:Ctx nat n) B x
 (family:Typed G B(lift_closed binary))(argument:Typed G x(lift_closed Domain))
 (good:NegativeLogic.inhabited G(GoodAt x)):
 NegativeLogic.inhabited G(FunctionalCases.induction_result(app(lift_closed abstraction)B)x).
Proof.
 apply FunctionalCases.specialize_good;[exact argument|exact good|].
 pose proof(lift_closed_typed G _ _ abstraction_typed)as formed.
 unfold lift_closed in formed;rewrite !rename_arrow in formed;exact(arrow_application _ _ _ _ _ formed family).
Qed.
Print Assumptions abstraction_typed.
Print Assumptions use_at_good.
