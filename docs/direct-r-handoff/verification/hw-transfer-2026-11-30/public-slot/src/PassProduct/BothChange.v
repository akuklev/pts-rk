(** An accepted original product with two contracting children, at every k. *)
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Greedy.
From PTSrk.SelfConsistency Require ExplicitJudgments ExplicitProofChecker.
Module E := ExplicitJudgments.ExplicitJudgments.
Module Checker := ExplicitProofChecker.ExplicitProofChecker.
Local Notation Z := (𝓤 0).
Definition domain {n} k : Term nat n := app (lam Z (𝓤 k)) Z.
Definition fiber {n} k : Term nat (S n) := app (lam (𝓤 k) (var fzero)) (var fzero).
Definition source k : Term nat 0 := Π (domain k) (fiber k).
Definition target k : Term nat 0 := Π (𝓤 k) (var fzero).

Definition domain_typed n (G:Ctx nat n) (w:E.wf G) k : E.typ G (domain k) Z.
Proof.
 pose (z := E.typ_sort _ 0 w). pose (wz := E.wf_extend _ _ _ z).
 exact (E.typ_application G Z Z _ _ (E.typ_lambda G Z Z (𝓤 k) 0 0
   z (E.typ_sort _ 0 wz) (E.typ_sort _ k wz)) z).
Defined.

Definition domain_beta n (G:Ctx nat n) (w:E.wf G) k : E.equal G (domain k) (𝓤 k) Z.
Proof.
 pose (z := E.typ_sort _ 0 w). pose (wz := E.wf_extend _ _ _ z).
 exact (E.equal_beta G Z Z (𝓤 k) Z 0 0 z (E.typ_sort _ 0 wz) (E.typ_sort _ k wz) z).
Defined.

Definition product_proof k : E.typ ε (source k) (𝓤 (Nat.max 1 k)).
Proof.
 pose (a := domain_typed 0 ε E.wf_empty k).
 pose (wa := E.wf_extend _ _ _ a).
 pose (old_var := E.typ_conversion _ (var fzero) (domain k) (𝓤 k) 0
   (E.typ_variable _ fzero wa) (domain_beta _ _ wa k)).
 pose (uk := E.typ_sort _ k wa). pose (wu := E.wf_extend _ _ _ uk).
 pose (id := E.typ_lambda _ (𝓤 k) (𝓤 k) (var fzero) 0 0
   uk (E.typ_sort _ k wu) (E.typ_variable _ fzero wu)).
 exact (E.typ_product ε (domain k) (fiber k) 0 k a
   (E.typ_application _ (𝓤 k) (𝓤 k) _ _ id old_var)).
Defined.

Theorem two_changed_children k :
 Checker.check (Checker.quote_typing (product_proof k)) = true /\
 @domain 0 k <> 𝓤 k /\ @fiber 0 k <> var fzero /\
 Greedy.greedy (source k) = target k.
Proof.
 split; [exact (proj2 (Checker.typing_quotation_checked _ _ _ _ (product_proof k)))|].
 repeat split; discriminate.
Qed.
Print Assumptions two_changed_children.
