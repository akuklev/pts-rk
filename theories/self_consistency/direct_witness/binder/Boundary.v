(** The actual result of the twice-used dependent application cannot be
    returned directly as the motive of the numerical evaluation graph. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions DefEq.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From PTSrk.SelfConsistency Require Import InvariantObstructions.
From DirectWitness Require Import Run Retained Example.
Import Core CommonCodes.

Definition motive := lam Run.cell (lift_closed Example.result_type).
Theorem packet_grade : Typed ε Example.result_type (𝓤 4).
Proof. Retained.check_term. Qed.

Theorem motive_at_four : Typed ε motive (Arrow Run.cell (𝓤 4)).
Proof. Retained.check_term. Qed.

Theorem motive_rejected : ~ Typed ε motive (Arrow Run.cell (𝓤 1)).
Proof.
 intro H. pose proof (uniqueness_of_typing ε _ _ _ motive_at_four H) as E.
 apply equiv_Π_inversion in E as [_ E]. apply equiv_𝓤_inversion in E. discriminate.
Qed.

Theorem packet_rejected : ~ Typed ε Example.result_type (𝓤 1).
Proof.
 intro H. discriminate (InvariantObstructions.sort_unique ε _ _ _ packet_grade H).
Qed.
Print Assumptions packet_grade.
Print Assumptions motive_at_four.
Print Assumptions motive_rejected.
Print Assumptions packet_rejected.
