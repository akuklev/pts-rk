(** Specialize just the three address reads before executable replay. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Run.
From DirectBinder Require Import Shape Cursor Fields Decode.
From DirectAdmission Require Import Formation Neutral.
Import Core CommonCodes.
Definition stage c : option (Term nat 0) :=
 if ExplicitProofChecker.check c then
 D <- slice Dpath c ;; i <- slice Rpath c ;; wf <- slice Wpath c ;;
 Some (call (Fields.encode D) (Fields.encode i) (Fields.encode wf)) else None.
Theorem specializes c t : stage c=Some t ->
 app (app program (Fields.encode c)) (provide (raw c)) =ᵝ t.
Proof.
 unfold stage. destruct (ExplicitProofChecker.check c); [|discriminate].
 destruct (slice Dpath c) as [D|] eqn:Hd; [|discriminate].
 cbn [bind]. destruct (slice Rpath c) as [i|] eqn:Hi; [|discriminate].
 cbn [bind]. destruct (slice Wpath c) as [wf|] eqn:Hw; [|discriminate].
 intro H; injection H as <-. unfold program.
 etransitivity; [eapply beta_app; [apply beta_contract|reflexivity]|].
 etransitivity; [apply beta_contract|].
 change (call (observe Dpath 0 (provide (raw c))) (observe Rpath 0 (provide (raw c)))
   (observe Wpath 0 (provide (raw c))) =ᵝ call (Fields.encode D) (Fields.encode i) (Fields.encode wf)).
 unfold call. apply beta_app; [apply beta_app; [apply beta_app; [reflexivity|]|]|].
 - eapply read_physical; [vm_compute; reflexivity|discriminate|exact Hd].
 - eapply read_physical; [vm_compute; reflexivity|discriminate|exact Hi].
 - eapply read_physical; [vm_compute; reflexivity|discriminate|exact Hw].
Qed.
Definition staged j := call (Fields.encode (ctx_code j)) (Fields.encode (encode_nat j)) (Fields.encode (wf_code j)).
Lemma actual j : stage (original j) = Some (staged j).
Proof.
 unfold stage. unfold original at 1. rewrite (proj2 (ExplicitProofChecker.typing_quotation_checked _ _ _ _ (Neutral.source j))).
 destruct (physical j) as [D [R W]]. rewrite D,R,W. reflexivity.
Qed.
Lemma rejects_missing_child : stage (ExplicitProofChecker.node
 (ExplicitRuleCodes.RApplication (ctx 3) (𝓤 0) (𝓤 3) (var fzero) (𝓤 0)) nil)=None.
Proof. vm_compute; reflexivity. Qed.
Print Assumptions specializes.
Print Assumptions actual.
Print Assumptions rejects_missing_child.
