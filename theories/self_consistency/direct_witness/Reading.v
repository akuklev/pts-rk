(** A single direct classifier per query. Standard specialization uses the
    very same graph for a true typing query and for the Bottom query. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectRCheck.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From DirectWitness Require Import Observation Machine Graph Run.
Import ListNotations CommonCodes Core Structural.
Local Abbreviation v := NVar.
Definition canonical := loop Id Nil Nil (succ prev).
Definition window := andp (le (slot 0) (slot 2)) (le (slot 1) (slot 2)).
Definition gen_ok n : run canonical (num n) = num n.
Proof. unfold canonical. rewrite (execute Id Nil Nil (succ prev) (num n) n eq_refl).
 induction n; [reflexivity|exact (f_equal (fork tip) IHn)]. Qed.
Definition budget_input p w b := fork (num p) (fork (num w) (fork (num b) tip)).
Lemma window_ok p w b : p<=b -> w<=b -> run window (budget_input p w b) = num 1.
Proof.
 intros P W. unfold window.
 rewrite (bool_and _ _ _ _ _ (le_run (slot 0) (slot 2) (budget_input p w b) p b eq_refl eq_refl) (le_run (slot 1) (slot 2) (budget_input p w b) w b eq_refl eq_refl)).
 apply Nat.leb_le in P,W. now rewrite P,W.
Qed.

Definition z := NClosed empty.
Definition yes := nodeN z z.
Definition J e x y := proofN (nodeN e (nodeN x y)).
Definition gen x := J (v 1) x x.
Definition room p w b := J (v 2) (nodeN p (nodeN w (nodeN b z))) yes.
Definition obs p w := J (v 0) (nodeN w (nodeN p z)) yes.
Definition params := [(0,C);(1,C);(2,C)].
Definition telescope := [(3,C);(10,gen (v 3));(4,C);(11,gen (v 4));(5,C);
 (12,gen (v 5));(13,room (v 3) (v 4) (v 5));(14,obs (v 3) (v 4))].
Definition classifier := close (nlams params (npis telescope (NClosed Bottom))) eq_refl.
Definition classifier_type := close (npis params (NSort 5)) eq_refl.
Lemma classifier_typed : Typed ε classifier classifier_type.
Proof. RkCheck.certify_with 256. Qed.
Definition Kusing {n} (q g r:Term nat n) := app (app (app (lift_closed classifier) q) g) r.
Definition K F := Kusing (quote (code (compile F))) (quote (code canonical)) (quote (code window)).
Lemma K_rank F : Typed ε (K F) (𝓤 5).
Proof.
 unfold K,Kusing. rewrite lift_closed_zero.
 pose proof classifier_typed as T. change (Typed ε classifier (Arrow cell (Arrow cell (Arrow cell (𝓤 5))))) in T.
 repeat (eapply arrow_application; [|apply quote_typed]); exact T.
Qed.

Definition attack_open := compile_open (nlams [(10,gen (v 3));(11,gen (v 4));(12,gen (v 5));
  (13,room (v 3) (v 4) (v 5));(14,obs (v 3) (v 4));
  (15,napps (NClosed classifier) (map v [0;1;2]))]
  (napps (v 15) (map v [3;10;4;11;5;12;13;14]))).
Definition application_type {n} (env:nat->Term nat n) :=
 let read e x y := proof_at (combine e (combine x y)) in
 let nil := lift_closed empty in let t := combine nil nil in
 let p := env 3 in let w := env 4 in let b := env 5 in
 fold_right Arrow (Arrow (Kusing (env 0) (env 1) (env 2)) (lift_closed Bottom))
  [read (env 1) p p;read (env 1) w w;read (env 1) b b;
   read (env 2) (combine p (combine w (combine b nil))) t;
   read (env 0) (combine w (combine p nil)) t].
Lemma apply_open : Typed (context 7) attack_open (application_type variable).
Proof.
 eapply (HeadConversionCheck.infer_from_sorted 256);
 [apply (RkCheck.check_ctx_sound 256); vm_compute; reflexivity
 |eapply (HeadConversionCheck.infer_sound 256); [apply (RkCheck.check_ctx_sound 256); vm_compute; reflexivity|vm_compute; reflexivity]
 |vm_compute; reflexivity].
Qed.
Definition specialize xs := replace (fun i=>values xs (number i)) attack_open.
Lemma specialize_typed xs : Typed ε (specialize xs) (application_type (values xs)).
Proof.
 pose proof (typing_replace _ _ _ apply_open 0 ε (fun i=>values xs (number i))) as H.
 specialize (H ltac:(intro i; rewrite context_type; unfold cell_at;
  rewrite replace_lift_closed,lift_closed_zero; apply quote_typed)).
 unfold application_type in *; cbn [fold_right] in *; repeat rewrite replace_arrow in H;
 unfold Kusing,proof_at,combine in *; repeat rewrite replace_application in H;
 repeat rewrite replace_lift_closed in H. exact H.
Qed.
Definition trace_certificate F p w (H: accepts F p w = true) :
 certified (claim (compile F) (input p w) (num 1)).
Proof.
 pose proof (evaluation (compile F) (input p w)) as proof.
 rewrite (compile_exact F _ _ (input_ok p w)) in proof.
 unfold accepts in H; rewrite H in proof; exact proof.
Defined.

Definition instance F p w b (P:p<=b) (W:w<=b) :
 {k:Term nat 0 | Typed ε k (Arrow (proof_at (quote (claim (compile F) (input p w) (num 1))))
                                 (Arrow (K F) Bottom))}.
Proof.
 pose (xs := [code (compile F);code canonical;code window;num p;num w;num b]).
 pose proof (specialize_typed xs) as T.
 assert (canonical_proof:forall n, certified (claim canonical (num n) (num n))).
 { intro n; pose proof (evaluation canonical (num n)) as D. rewrite gen_ok in D. exact D. }
 destruct (canonical_proof p) as [pg PG], (canonical_proof w) as [wg WG],
   (canonical_proof b) as [bg BG].
 pose proof (evaluation window (budget_input p w b)) as gap.
 rewrite (window_ok p w b P W) in gap. destruct gap as [budget paid].
 exists (app (app (app (app (specialize xs) pg) wg) bg) budget).
 unfold application_type in T; cbn [fold_right] in T.
 exact (arrow_application _ _ _ _ _ (arrow_application _ _ _ _ _
     (arrow_application _ _ _ _ _ (arrow_application _ _ _ _ _ T PG) WG) BG) paid).
Defined.
Definition attack F p w b (P:p<=b) (W:w<=b) (H:accepts F p w=true) :
 {u:Term nat 0 | Typed ε u (Arrow (K F) Bottom)}.
Proof.
 destruct (instance F p w b P W) as [k hk], (trace_certificate F p w H) as [run hr].
 exists (app k run). exact (arrow_application _ _ _ _ _ hk hr).
Defined.
Definition standard_attack F p w := attack F p w (Nat.max p w) (Nat.le_max_l _ _) (Nat.le_max_r _ _).
Definition identity_attack := standard_attack Published.ProofTrace identity_code
  (proj1_sig identity_trace) (proj2_sig identity_trace).
Definition bottom_attack := standard_attack Published.A.
Definition direct_classifier := K Published.A.
Theorem use_bottom p w (H:accepts Published.A p w=true) :
 forall t, Typed ε t direct_classifier ->
 Typed ε (app (proj1_sig (bottom_attack p w H)) t) Bottom.
Proof. intros t T. exact (arrow_application _ _ _ _ _ (proj2_sig (bottom_attack p w H)) T). Qed.
Print Assumptions instance.
Print Assumptions use_bottom.
Print Assumptions K_rank.
Print Assumptions specialize_typed.
Print Assumptions standard_attack.
Print Assumptions identity_attack.
Print Assumptions bottom_attack.
