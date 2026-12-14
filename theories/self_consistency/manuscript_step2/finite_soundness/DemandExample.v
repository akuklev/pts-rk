(** A signed application at two distinct, beta-convertible type operands. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ExplicitProofChecker ExplicitRuleCodes
  ProofBinaryCodec StructuralCodes ExplicitBinaryProofs ArithmeticCheckerProgram
  ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticTreeCodes.
From FiniteSoundness Require Import RankOneTests ApplicationDemands ApplicationTableEA.
Import ListNotations ExplicitRuleCodes.ExplicitRuleCodes.
Local Abbreviation node := ExplicitProofChecker.node.
Definition old : Term nat 0 := app (lam (𝓤 1) (var fzero)) first.
Definition operand : E.equal ε old first (𝓤 1).
Proof. apply (E.equal_beta ε (𝓤 1) (𝓤 1) (var fzero) first 0 0);unfold first,ground;certify. Defined.
Definition operator := E.equal_reflexive ε identity_family (Π (𝓤 1) identity_type) family.
Definition signed := E.equal_application ε (𝓤 1) identity_type identity_family identity_family old first operator operand.
Definition path_source := ExplicitProofChecker.quote_equality signed.
Definition source := ProofBinaryCodec.encode path_source.
Lemma accepted : ExplicitBinaryProofs.proof_check source=true.
Proof. unfold source,ExplicitBinaryProofs.proof_check;rewrite ProofBinaryCodec.roundtrip.
  exact (proj2 (proj2 (proj2 ExplicitProofChecker.quotation_complete) _ _ _ _ _ signed) _ (Nat.le_refl _)).
Qed.
Theorem different_fibres : subst identity_type old <> subst identity_type first.
Proof. discriminate. Qed.
Definition new_judgment := EqualityJudgment ε (app identity_family old) (app identity_family first) (subst identity_type first).
Definition alternate := other ε (𝓤 1) identity_type identity_family identity_family old first
  (ExplicitProofChecker.quote_equality operator) (ExplicitProofChecker.quote_equality operand).
Lemma root_demands : at_path path_source [] =
  [sub identity_type old;sub identity_type first;alternate;
   typed_tree (EqualityJudgment ε identity_family identity_family (Π (𝓤 1) identity_type)) (ExplicitProofChecker.quote_equality operator);
   typed_tree (EqualityJudgment ε old first (𝓤 1)) (ExplicitProofChecker.quote_equality operand)].
Proof. unfold at_path;cbn [follow];unfold path_source,signed;cbn [ExplicitProofChecker.quote_equality];rewrite node_children;reflexivity. Qed.
Lemma alternate_selected : In alternate (binary_rows source [[]]).
Proof. unfold binary_rows,source;rewrite ProofBinaryCodec.roundtrip.
  unfold selected,table;cbn [flat_map];rewrite root_demands;cbn [map List.app In];tauto.
Qed.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes.
Theorem signed_ea :
  sigT (fun w:nat => forall G V T,derives G (Le (numeral w) V)->derives G (model V T (Succ V))->
    derives G (read T V alternate)).
Proof. destruct (binary_stage source [[]] accepted) as [w run];exists w;intros G V T L M.
  exact (lookup _ _ _ _ _ alternate_selected (run G V T L M)). Defined.
Print Assumptions accepted.
Print Assumptions different_fibres.
Print Assumptions signed_ea.

(** The old requests and the new dependent observations coexist. The parent
    is selected by a premise path in an arbitrary accepted binary tree. *)
Section ReturnedOperand.
Context {n} (G:Ctx nat n) (B:Term nat (S n)) (f D:Term nat n)
  (C t:Term nat (S n)) (x:Term nat n) (a b:nat) (fn dom fam body arg:code)
  (p:nat) (root:code) (path:list nat) (ps:list (list nat))
  (ok:ExplicitBinaryProofs.proof_check p=true) (dec:ProofBinaryCodec.decode p=Some root)
  (site:follow path root=Some (RApplication G (subst C x) B f (app (lam D t) x),
    [fn;operand_source G D C t x a b dom fam body arg])).
Let extra:=operand_step_rows G B f D C t x a b fn dom fam body arg.
Let previous:=binary_stage p ps ok.
Theorem returned_operand_ea :
  sigT (fun w:nat => ((projT1 previous<=w) * (forall J V T,
    derives J (Le (numeral w) V) -> derives J (model V T (Succ V)) ->
    derives J (And (packet T V (binary_rows p ps)) (packet T V extra))))%type).
Proof.
  apply (advance _ _ _ (projT2 previous)).
  assert (checked:ExplicitProofChecker.check root=true) by
    (pose proof ok as verdict;unfold ExplicitBinaryProofs.proof_check in verdict;rewrite dec in verdict;exact verdict).
  exact (operand_step G B f D C t x a b fn dom fam body arg root path checked site).
Defined.
End ReturnedOperand.
Print Assumptions returned_operand_ea.
