(** The one-copy compiler still admits the same literal ground
    specializations, including an independently inhabited proof query. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Machine Graph Run Reading Observation.
From DirectAdmission Require Import Compact Wire.
Import ListNotations Core CommonCodes Structural.
Definition Kc F := Wire.K true F.
Lemma ranked F : Typed ε (Kc F) (𝓤 5).
Proof.
 unfold Kc,Wire.K,Kusing; rewrite lift_closed_zero.
 pose proof classifier_typed as T. change (Typed ε classifier (Arrow cell (Arrow cell (Arrow cell (𝓤 5))))) in T.
 repeat (eapply arrow_application; [|apply quote_typed]); exact T.
Qed.
Definition obs_ok F p w (H:accepts F p w=true) :
 certified (claim (compiler F) (input p w) (num 1)).
Proof.
 pose proof (evaluation (compiler F) (input p w)) as proof.
 rewrite (exact_run F _ _ (input_ok p w)) in proof.
 unfold accepts in H; rewrite H in proof; exact proof.
Defined.
Definition generates n : certified (claim canonical (num n) (num n)).
Proof. pose proof (evaluation canonical (num n)) as D. rewrite gen_ok in D; exact D. Defined.
Definition attack F p w (H:accepts F p w=true) :
 {u:Term nat 0 | Typed ε u (Arrow (Kc F) Bottom)}.
Proof.
 pose (b:=Nat.max p w).
 pose (xs:=[code (compiler F);code canonical;code window;num p;num w;num b]).
 pose proof (specialize_typed xs) as T.
 destruct (generates p) as [pg PG], (generates w) as [wg WG], (generates b) as [bg BG].
 pose proof (evaluation window (budget_input p w b)) as gap.
 rewrite (window_ok p w b (Nat.le_max_l _ _) (Nat.le_max_r _ _)) in gap.
 destruct gap as [budget paid]. destruct (obs_ok _ _ _ H) as [trace ok].
 exists (app (app (app (app (app (specialize xs) pg) wg) bg) budget) trace).
 unfold application_type in T; cbn [fold_right] in T.
 exact (arrow_application _ _ _ _ _ (arrow_application _ _ _ _ _
   (arrow_application _ _ _ _ _ (arrow_application _ _ _ _ _
   (arrow_application _ _ _ _ _ T PG) WG) BG) paid) ok).
Defined.
Definition bottom_attack := attack Published.A.
Definition positive_control := attack Published.ProofTrace identity_code
 (proj1_sig identity_trace) (proj2_sig identity_trace).
Print Assumptions ranked.
Print Assumptions bottom_attack.
Print Assumptions positive_control.
