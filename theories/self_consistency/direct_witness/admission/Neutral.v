(** A neutral operator whose product is created by a typed beta conversion.
    No node in the original derivation need certify the exposed formation. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker
 ElementaryArithmeticSyntax NormalFormAlgebra.
From DirectWitness Require Import Observation.
From DirectBinder Require Source.
Import ExplicitRuleCodes.ExplicitRuleCodes ExplicitProofChecker.ExplicitProofChecker.
Module Old := Observation.Source.
Local Abbreviation U := (𝓤 0).

Definition body {n} : Term nat (S n) := Π U (var (fsucc fzero)).
Definition oldTy {n} j : Term nat n := app (lam U body) (𝓤 j).
Definition exposed {n} j : Term nat n := Π U (𝓤 j).
Definition ctx j := ε & oldTy j.
Definition extend {n} {D:Ctx nat n} (d:Old.wf D) :=
 Old.wf_extend D U 0 (Old.typ_sort D 0 d).
Definition body_ok {n} {D:Ctx nat n} (d:Old.wf D) : Old.typ (D & U) body (𝓤 1) :=
 Old.typ_product _ U (var (fsucc fzero)) 0 0
 (Old.typ_sort _ 0 (extend d)) (Old.typ_variable _ (fsucc fzero) (extend (extend d))).
Definition declared j : Old.typ ε (oldTy j) (𝓤 1) :=
 Old.typ_application ε U (𝓤 1) (lam U body) (𝓤 j)
 (Old.typ_lambda ε U (𝓤 1) body 0 0 (Old.typ_sort ε 0 Old.wf_empty)
 (Old.typ_sort _ 1 (extend Old.wf_empty)) (body_ok Old.wf_empty))
 (Old.typ_sort ε j Old.wf_empty).
Definition context_ok j := Old.wf_extend ε (oldTy j) 1 (declared j).
Definition equation j : Old.equal (ctx j) (oldTy j) (exposed j) (𝓤 1) :=
 Old.equal_beta (ctx j) U (𝓤 1) body (𝓤 j) 0 0
 (Old.typ_sort _ 0 (context_ok j)) (Old.typ_sort _ 1 (extend (context_ok j)))
 (body_ok (context_ok j)) (Old.typ_sort _ j (context_ok j)).
Definition converted j :=
 Old.typ_conversion (ctx j) (var fzero) (oldTy j) (exposed j) 1
 (Old.typ_variable _ fzero (context_ok j)) (equation j).
Definition source j : Old.typ (ctx j) (app (var fzero) (𝓤 0)) (𝓤 j) :=
 Old.typ_application (ctx j) U (𝓤 j) (var fzero) U (converted j)
 (Old.typ_sort _ 0 (context_ok j)).
Definition reconstructed j : Old.typ (ctx j) (exposed j) (𝓤 1) :=
 Old.typ_product _ U (𝓤 j) 0 0 (Old.typ_sort _ 0 (context_ok j))
 (Old.typ_sort _ j (extend (context_ok j))).
Lemma positive j : exists w, Observation.accepts Observation.Published.ProofTrace
 (Observation.Check.quote (source j)) w = true.
Proof.
 destruct (proj2 (Observation.Published.proof_trace_exact
  (ElementaryArithmeticSyntax.extend (Observation.Check.quote (source j)) (fun _=>0)))
  (Observation.Check.quoted_proof_checked _ _ _ _ (source j))) as [w H].
 exists w; apply Observation.exact_eval; exact H.
Qed.
(* Exhaustively visit certificate children. Exhaustion of the structural
   fuel fails closed, so a true result rules out every descendant. *)
Fixpoint absent fuel (target root:code) :=
 match fuel,root with
 | S f, Pair j (Pair _ cs) => match decode_list cs with
   | Some ps => negb (code_eqb j target) && forallb (absent f target) ps
   | None => false end
 | _,_ => false end.
Lemma absent_sound root c (path:Source.occurs root c) : forall fuel target,
 absent fuel target root=true -> claim c<>target.
Proof.
 induction path as [c|r ps ch c member path IH]; intros [|f] target ok; try discriminate.
 - destruct c as [tag|j [tag|r cs]]; try discriminate.
   cbn [absent] in ok. destruct (decode_list cs); try discriminate.
   apply andb_true_iff in ok as [H _]. apply negb_true_iff in H.
   intro E. unfold claim in E; subst. rewrite code_eqb_refl in H; discriminate.
 - cbn [node absent] in ok. rewrite list_roundtrip in ok.
   apply andb_true_iff in ok as [_ ok]. apply forallb_forall with (x:=ch) in ok; auto.
   eapply IH; exact ok.
Qed.
Definition row j := encode_judgment (TypingJudgment (ctx j) (exposed j) (𝓤 1)).
Theorem missing_formation c : Source.occurs (quote_typing (source 3)) c -> claim c <> row 3.
Proof. intro H. eapply (absent_sound _ _ H 32). vm_compute; reflexivity. Qed.
Print Assumptions positive.
Print Assumptions missing_formation.
Print Assumptions reconstructed.
