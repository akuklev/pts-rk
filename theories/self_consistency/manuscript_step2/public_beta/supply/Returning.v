(** A returning operator and operand with a nonaligned selected domain.
    The result family uses the argument in both fields of its product. *)
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Greedy.
From PTSrk.SelfConsistency Require ExplicitJudgments ExplicitProofChecker.
Module E := ExplicitJudgments.ExplicitJudgments.
Module C := ExplicitProofChecker.ExplicitProofChecker.
Local Notation Z := (𝓤 0).

Definition delay {n} k : Term nat n := app (lam Z (𝓤 k)) Z.
Definition family {n} : Term nat (S n) := Π (var fzero) (var (fsucc fzero)).
Definition body {n} : Term nat (S n) := lam (var fzero) (var fzero).
Definition returned {n} : Term nat n := lam Z body.
Definition operator {n} : Term nat n := app (lam Z returned) Z.
Definition output {n} k : Term nat n := lam (𝓤 k) (var fzero).

Section Original.
Context {n} (G : Ctx nat n) (w : E.wf G).
Let z := E.typ_sort G 0 w.
Let wz := E.wf_extend G Z 0 z.

Definition delay_proof k : E.typ G (delay k) Z :=
 E.typ_application G Z Z _ _ (E.typ_lambda G Z Z (𝓤 k) 0 0
 z (E.typ_sort _ 0 wz) (E.typ_sort _ k wz)) z.

Definition delay_step k : E.equal G (delay k) (𝓤 k) Z :=
 E.equal_beta G Z Z (𝓤 k) Z 0 0 z (E.typ_sort _ 0 wz) (E.typ_sort _ k wz) z.

Let x := E.typ_variable (G & Z) fzero wz.
Let wx := E.wf_extend (G & Z) (var fzero) 0 x.
Let fiber := E.typ_variable _ (fsucc fzero) wx.

Definition formed : E.typ (G & Z) family (𝓤 1) :=
 E.typ_product _ _ _ 0 0 x fiber.
Definition open_body : E.typ (G & Z) body family :=
 E.typ_lambda _ _ _ _ 0 0 x fiber (E.typ_variable _ fzero wx).
Definition returned_proof : E.typ G returned (Π Z family) :=
 E.typ_lambda G Z family body 0 1 z formed open_body.
Definition principal_formed : E.typ G (Π Z family) (𝓤 1) :=
 E.typ_product G Z family 0 1 z formed.

Definition align : E.equal G (Π Z family) (Π (delay 0) family) (𝓤 1) :=
 E.equal_product G Z (delay 0) family family 0 1
 (E.equal_symmetric _ _ _ _ (delay_step 0)) (E.equal_reflexive _ _ _ formed).
End Original.

Section Site.
Context {n} (G : Ctx nat n) (w : E.wf G) (k : nat).
Let z := E.typ_sort G 0 w.
Let wz := E.wf_extend G Z 0 z.
Let g := returned_proof (G & Z) wz.
Let p := principal_formed (G & Z) wz.

Definition principal_op : E.typ G operator (Π Z family) :=
 E.typ_application G Z (Π Z family) _ _ (E.typ_lambda G Z _ _ 0 1 z p g) z.
Definition op_beta : E.equal G operator returned (Π Z family) :=
 E.equal_beta G Z (Π Z family) returned Z 0 1 z p g z.
Let old_op := E.typ_conversion G _ _ _ 1 principal_op (align G w).
Let signed_op := E.equal_conversion G _ _ _ _ 1 op_beta (align G w).
Let domain_edge := E.equal_symmetric G _ _ _ (delay_step G w 0).
Let old_arg := E.typ_conversion G _ _ _ 0 (delay_proof G w k) domain_edge.
Let signed_arg := E.equal_conversion G _ _ _ _ 0 (delay_step G w k) domain_edge.
Let uk := E.typ_sort G k w.
Let wk := E.wf_extend G (𝓤 k) 0 uk.

Definition source_proof : E.typ G (app operator (delay k)) (family ◁ delay k) :=
 E.typ_application G (delay 0) family _ _ old_op old_arg.
Definition child_congruence : E.equal G (app operator (delay k)) (app returned (𝓤 k))
 (family ◁ delay k) := E.equal_application G (delay 0) family _ _ _ _ signed_op signed_arg.
Definition result_alignment : E.equal G (family ◁ 𝓤 k) (family ◁ delay k) (𝓤 1) :=
 E.equal_product G (𝓤 k) (delay k) (𝓤 k) (delay k) 0 0
 (E.equal_symmetric _ _ _ _ (delay_step G w k))
 (E.equal_symmetric _ _ _ _ (delay_step _ wk k)).
Definition output_proof : E.typ G (output k) (family ◁ delay k) :=
 E.typ_conversion G _ _ _ 1
 (E.typ_lambda G (𝓤 k) (𝓤 k) (var fzero) 0 0 uk
 (E.typ_sort _ k wk) (E.typ_variable _ fzero wk)) result_alignment.
Definition signed_output : E.equal G (app operator (delay k)) (output k) (family ◁ delay k) :=
 E.equal_transitive _ _ _ _ _ child_congruence
 (E.equal_conversion _ _ _ _ _ 1
 (E.equal_beta G Z family body (𝓤 k) 0 1 z (formed G w) (open_body G w) uk)
 result_alignment).

Theorem returning_family :
 @operator n <> returned /\ @delay n 0 <> Z /\ @delay n k <> 𝓤 k /\
 (@family n ◁ delay k) <> (family ◁ 𝓤 k) /\
 Greedy.greedy (@operator n) = returned /\ Greedy.greedy (@delay n k) = 𝓤 k /\
 Greedy.greedy (app (@operator n) (delay k)) = output k /\
 C.check (C.quote_typing source_proof) = true /\
 C.check (C.quote_typing output_proof) = true /\
 C.check (C.quote_equality signed_output) = true.
Proof.
 destruct (proj2 (proj2 C.quotation_complete) _ _ _ _ _ signed_output) as [_ signed].
 repeat split; first [discriminate | reflexivity |
 exact (proj2 (C.typing_quotation_checked _ _ _ _ source_proof)) |
 exact (proj2 (C.typing_quotation_checked _ _ _ _ output_proof)) |
 apply signed; reflexivity].
Qed.
End Site.
Print Assumptions returning_family.

(** Physical examples with the precise two result shapes of FundedSite.
    The source operator must itself contract before this application fires. *)
Definition sort_operator {n} b : Term nat n := app (lam Z (lam Z (𝓤 b))) Z.
Section Matched.
Context {n} (G : Ctx nat n) (w : E.wf G) (b k : nat).
Let z0 := E.typ_sort G 0 w.
Let wg := E.wf_extend G Z 0 z0.
Let z1 := E.typ_sort _ 0 wg.
Let wg2 := E.wf_extend _ Z 0 z1.
Let z2 := E.typ_sort _ 0 wg2.
Let op_type := E.typ_product (G & Z) Z Z 0 0 z1 z2.
Let constant := E.typ_lambda (G & Z) Z Z (𝓤 b) 0 0 z1 z2 (E.typ_sort _ b wg2).
Let mk := E.typ_lambda G Z (Π Z Z) (lam Z (𝓤 b)) 0 1 z0 op_type constant.
Let fn := E.typ_application G Z (Π Z Z) _ Z mk z0.
Let signed_fn := E.equal_beta G Z (Π Z Z) _ Z 0 1 z0 op_type constant z0.
Definition matched_source : E.typ G (app (sort_operator b) (delay k)) Z :=
 E.typ_application G Z Z _ _ fn (delay_proof G w k).
Definition matched_edge : E.equal G (app (sort_operator b) (delay k)) (𝓤 b) Z :=
 E.equal_transitive _ _ _ _ _
 (E.equal_application G Z Z _ _ _ _ signed_fn (delay_step G w k))
 (E.equal_beta G Z Z (𝓤 b) (𝓤 k) 0 0 z0 z1 (E.typ_sort _ b wg) (E.typ_sort _ k w)).

Theorem matched_returns :
 @sort_operator n b <> lam Z (𝓤 b) /\ @delay n k <> 𝓤 k /\
 Greedy.greedy (@sort_operator n b) = lam Z (𝓤 b) /\
 Greedy.greedy (app (@sort_operator n b) (delay k)) = 𝓤 b /\
 C.check (C.quote_typing matched_source) = true /\ C.check (C.quote_equality matched_edge) = true.
Proof.
 destruct (proj2 (proj2 C.quotation_complete) _ _ _ _ _ matched_edge) as [_ checked].
 repeat split; first [discriminate | reflexivity | exact (proj2 (C.typing_quotation_checked _ _ _ _ matched_source)) |
 apply checked; reflexivity].
Qed.
End Matched.
Print Assumptions matched_returns.
