(** The old source uses the converted neutral as an argument under an
    application. A second application needs the synthesized product itself
    as its type argument, and its result depends on that product. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ExplicitRuleCodes StructuralCodes.
From DirectWitness Require Import Observation.
From DirectBinder Require Import Source.
From DirectAdmission Require Import Neutral Formation.
Import ListNotations.
Module O := Observation.Source.
Module Ck := ExplicitProofChecker.ExplicitProofChecker.
Local Abbreviation U := (𝓤 0).
Definition family {n} : Term nat (S n) := Π (var fzero) (var(fsucc fzero)).
Definition poly {n} : Term nat n := lam (𝓤 1)(lam (var fzero)(var fzero)).
Definition op j : O.typ(ctx j) poly (Π (𝓤 1) family).
Proof.
 pose (D:=ctx j). pose (s:=O.typ_sort D 1(context_ok j)).
 pose (w:=O.wf_extend D (𝓤 1) 0 s).
 pose (a:=O.typ_variable (D & 𝓤 1) fzero w).
 pose (v:=O.wf_extend (D & 𝓤 1) (var fzero) 1 a).
 pose (b:=O.typ_variable _ (fsucc fzero) v).
 exact (O.typ_lambda D (𝓤 1) family (lam (var fzero)(var fzero)) 0 2 s
  (O.typ_product _ _ _ 1 1 a b)
  (O.typ_lambda _ (var fzero)(var(fsucc fzero))(var fzero) 1 1 a b (O.typ_variable _ fzero v))).
Defined.
Definition middle j : O.typ(ctx j) (app(lam (𝓤 j)(Π U U))(app(var fzero)U)) (𝓤 1).
Proof.
 pose (s:=O.typ_sort (ctx j) j (context_ok j)). pose (wf:=O.wf_extend _ (𝓤 j) 0 s).
 exact (O.typ_application _ (𝓤 j) (𝓤 1) _ _
 (O.typ_lambda _ (𝓤 j)(𝓤 1)(Π U U) 0 0 s (O.typ_sort _ 1 wf)
 (O.typ_product _ U U 0 0 (O.typ_sort _ 0 wf)(O.typ_sort _ 0(Neutral.extend wf))))
 (Neutral.source j)).
Defined.
Definition apply_type j {x} (a:O.typ(ctx j)x(𝓤 1)) :=
 O.typ_application (ctx j) (𝓤 1) family poly x (op j) a.
Definition before j := apply_type j (middle j).
Definition after j := apply_type j (Neutral.reconstructed j).
Definition source j := Ck.quote_typing(before j).
Definition result j := Ck.quote_typing(after j).
Definition classifier j : Term nat 1 := Π (Neutral.exposed j) (Neutral.exposed j).
Lemma accepted j : Ck.check(result j)=true /\ Ck.claim(result j)=
 ExplicitRuleCodes.encode_judgment (ExplicitRuleCodes.TypingJudgment(ctx j)(app poly(Neutral.exposed j))(classifier j)).
Proof. split; [apply Ck.typing_quotation_checked|reflexivity]. Qed.
Lemma positive j : exists w, Observation.accepts Observation.Published.ProofTrace
 (Observation.Check.quote(before j)) w=true.
Proof.
 destruct (proj2 (Published.proof_trace_exact (ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.extend
 (Check.quote(before j))(fun _=>0))) (Check.quoted_proof_checked _ _ _ _ (before j))) as [w ok].
 exists w;apply exact_eval;exact ok.
Qed.
Lemma absent c : Source.occurs(source 3)c -> Ck.claim c<>Neutral.row 3.
Proof. intro H; eapply (Neutral.absent_sound _ _ H 64); vm_compute;reflexivity. Qed.
Print Assumptions accepted.
Print Assumptions positive.
Print Assumptions absent.
