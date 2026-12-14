(** An operand contracts and the caller's dependent classifier actually
    changes. Recover the returned typing at the old classifier by the literal
    conversion rule and the very same beta edge used for congruence. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitRuleCodes ExplicitProofChecker
  ProofBinaryCodec ExplicitBinaryProofs ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCheckerCoverageBase ArithmeticCheckerMeaning.
From FiniteSoundness Require Import RankOneTests ApplicationDemands ApplicationTableEA.
Import ListNotations ExplicitRuleCodes.ExplicitRuleCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation node:=ExplicitProofChecker.node.
Local Opaque ArithmeticCheckerCoverageBase.computes ArithmeticCheckerMeaning.enc.
Section Return.
Context {n} (G:Ctx nat n) (h:nat) (f x:Term nat n) (fn dom fam body arg:code).
Let U:Term nat n:=𝓤 h.
Let X:Term nat (S n):=var fzero.
Let u:=app (lam U X) x.
Let operand:=operand_source G U (𝓤 h) X x 0 0 dom fam body arg.
Let old:=app f u.
Let result:=app f x.
Let beta:=node (RBeta G U (𝓤 h) X x 0 0) [dom;fam;body;arg].
Let typed:=node (RApplication G U X f x) [fn;arg].
Let converted:=node (RConversion G result x u h) [typed;flip G u x U beta].
Let signed:=node (RApplicationEquality G U X f f u x)
  [node (RReflexivity G f (Π U X)) [fn];beta].
Definition answer:= [typed_tree (TypingJudgment G result u) converted;
                      typed_tree (EqualityJudgment G old result u) signed].
Theorem caller_rows root path (ok:ExplicitProofChecker.check root=true)
  (site:follow path root=Some (RApplication G U X f u,[fn;operand])) : Forall valid answer.
Proof.
  pose proof (checked_path _ _ _ _ _ ok site) as K;cbn [premises] in K;unfold connected in K.
  inversion K as [|? ? ? ? F tail];subst;inversion tail as [|? ? ? ? OP rest];subst.
  pose proof (tree_checked _ _ OP) as oc.
  pose proof (source_redex _ G U (𝓤 h) X x 0 0 dom fam body arg _ oc) as eqx.
  pose proof (checked_path [] _ _ _ _ oc (node_children _ _)) as I;cbn [premises] in I;unfold connected in I.
  inversion I as [|? ? ? ? _ rest1];subst;inversion rest1 as [|? ? ? ? TX rest2];subst.
  assert (TY:valid (typed_tree (TypingJudgment G result x) typed)).
  { apply (forest (RApplication G U X f x) [fn;arg]);constructor;[exact F|constructor;[exact TX|constructor]]. }
  assert (back:valid (typed_tree (EqualityJudgment G x u U) (flip G u x U beta))).
  { exact (flip_valid _ G u x U beta eqx). }
  unfold answer;constructor.
  - apply (forest (RConversion G result x u h) [typed;flip G u x U beta]);constructor;[exact TY|constructor;[exact back|constructor]].
  - constructor;[|constructor].
    apply (forest (RApplicationEquality G U X f f u x) [node (RReflexivity G f (Π U X)) [fn];beta]).
    constructor;[exact (refl_valid _ G f (Π U X) fn F)|constructor;[exact eqx|constructor]].
Qed.

Theorem caller_ea p root path ps (ok:ExplicitBinaryProofs.proof_check p=true)
  (dec:ProofBinaryCodec.decode p=Some root)
  (site:follow path root=Some (RApplication G U X f u,[fn;operand])) :
  sigT (fun w:nat => ((projT1 (binary_stage p ps ok)<=w) *
    (forall J V T,derives J (Le (numeral w) V) -> derives J (model V T (Succ V)) ->
      derives J (And (packet T V (binary_rows p ps)) (packet T V answer))))%type).
Proof.
  apply (advance _ _ _ (projT2 (binary_stage p ps ok))), (caller_rows root path);[|exact site].
  pose proof ok as verdict;unfold ExplicitBinaryProofs.proof_check in verdict;rewrite dec in verdict;exact verdict.
Defined.
End Return.
Print Assumptions caller_rows.
Print Assumptions caller_ea.

(** The polymorphic function is an actual context declaration. *)
Definition env : Ctx nat 1 := ε & Π (𝓤 1) (var fzero).
Local Abbreviation idarg := (lam (𝓤 1) (var fzero)).
Definition sample_op : E.typ env (var fzero) (Π (𝓤 1) (var fzero)).
Proof. unfold env;certify. Defined.
Definition sample_dom : E.typ env (𝓤 1) (𝓤 0).
Proof. unfold env;certify. Defined.
Definition sample_fam : E.typ (env & 𝓤 1) (𝓤 1) (𝓤 0).
Proof. unfold env;certify. Defined.
Definition sample_body : E.typ (env & 𝓤 1) (var fzero) (𝓤 1).
Proof. unfold env;certify. Defined.
Definition sample_x : E.typ env first (𝓤 1).
Proof. unfold env,first,ground;certify. Defined.
Definition sample_lambda:=E.typ_lambda env (𝓤 1) (𝓤 1) (var fzero) 0 0 sample_dom sample_fam sample_body.
Definition sample_arg:=E.typ_application env (𝓤 1) (𝓤 1) idarg first sample_lambda sample_x.
Definition sample:=E.typ_application env (𝓤 1) (var fzero) (var fzero) (app idarg first) sample_op sample_arg.
Definition sample_answer:=answer env 1 (var fzero) first (ExplicitProofChecker.quote_typing sample_op)
  (ExplicitProofChecker.quote_typing sample_dom) (ExplicitProofChecker.quote_typing sample_fam)
  (ExplicitProofChecker.quote_typing sample_body) (ExplicitProofChecker.quote_typing sample_x).
Theorem actual_return :
  sigT (fun w:nat=> forall J V T,derives J (Le (numeral w) V)->derives J (model V T (Succ V))->
    derives J (packet T V sample_answer)).
Proof.
  pose proof (caller_ea env 1 (var fzero) first _ _ _ _ _ (Binary.quote sample)
    (ExplicitProofChecker.quote_typing sample) [] [[]] (Binary.quoted_proof_checked _ _ _ _ sample)
    (ProofBinaryCodec.roundtrip _) (node_children _ _)) as P.
  destruct P as [w [L run]];exists w;intros J V T R M;exact (and_right _ _ _ (run J V T R M)).
Defined.
Print Assumptions actual_return.
