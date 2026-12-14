(** A closed two-application test. The changed product has a closed
    annotated operator and both its arguments are closed. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context DefEq AbstractRewriting.
From PTSrk.SelfConsistency Require Import ExplicitJudgments ElementaryArithmeticSyntax.
From Stdlib Require Import Logic.ConstructiveEpsilon.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Observation.
From DirectBinary Require Import Language.
From DirectCounted Require Import Binder Readback Checker.
Import Core CommonCodes Structural.
Module O := ExplicitJudgments.ExplicitJudgments.
Local Abbreviation U := (𝓤 0).
Local Abbreviation x := (var fzero).
Local Abbreviation outer := (var(fsucc fzero)).

Definition family {n} : Term nat(S n) := Π x outer.
Definition first h := ε & @Binder.domain 0 h.
Definition second h := first h & x.
Definition formed h := Binder.body O.wf_empty h.
Definition scope h : O.wf(second h) := O.wf_extend _ x 0 (formed h).
Definition previous h : O.typ(second h) outer U.
Proof.
 pose proof(O.typ_variable _ (fsucc fzero)(scope h)) as V.
 change(O.typ(second h) outer (shift(shift(Binder.domain h)))) in V.
 unfold shift in V;rewrite !Binder.rename_domain in V.
 exact(O.typ_conversion _ outer (Binder.domain h) U 0 V(Binder.equation(scope h)h)).
Defined.
Definition family_sorted h : O.typ(first h) family (𝓤 1) :=
 O.typ_product _ x outer 0 0 (formed h)(previous h).
Definition inner h : O.typ(first h)(lam x x) family :=
 O.typ_lambda _ x outer x 0 0 (formed h)(previous h)(O.typ_variable _ fzero(scope h)).
Definition operator h : Term nat 0 := lam (Binder.domain h) (lam x x).
Definition original h : O.typ ε (operator h)(Π (Binder.domain h) family) :=
 O.typ_lambda ε (Binder.domain h) family (lam x x) 0 1 (Binder.formation O.wf_empty h)
 (family_sorted h)(inner h).
Definition change h : O.equal ε (Π (Binder.domain h) family)(Π U family)(𝓤 1) :=
 O.equal_product ε (Binder.domain h) U family family 0 1 (Binder.equation O.wf_empty h)
 (O.equal_reflexive _ family (𝓤 1)(family_sorted h)).
Definition converted h := O.typ_conversion ε (operator h)(Π (Binder.domain h) family)
 (Π U family) 1 (original h)(change h).
Definition once h : O.typ ε (app(operator h)U)(Π U U) :=
 O.typ_application ε U family (operator h) U (converted h)(O.typ_sort ε 0 O.wf_empty).
Definition term h j := app(app(operator h)U)(𝓤 j).
Definition twice h j : O.typ ε (term h j) U :=
 O.typ_application ε U U (app(operator h)U)(𝓤 j)(once h)(O.typ_sort ε j O.wf_empty).
Definition typed h j : Typed ε (term h j) U := O.typing_original _ _ _ _ (twice h j).
Theorem returns h j : term h j =ᵝ 𝓤 j.
Proof.
 transitivity (@app nat 0 (lam U x) (𝓤 j)).
 - apply beta_app;[exact(beta_contract (Binder.domain h)(lam x x) U)|reflexivity].
 - exact(beta_contract U x (𝓤 j)).
Qed.
Definition join h := Readback.source(change h).
Definition code h j := Check.quote(twice h j).
Definition witness h j : {w | accepts Published.ProofTrace(code h j)w=true}.
Proof.
 apply constructive_indefinite_ground_description_nat;[intro;decide equality|].
 destruct(proj2(Published.proof_trace_exact(ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.extend
 (code h j)(fun _=>0)))(Check.quoted_proof_checked _ _ _ _ (twice h j))) as [w ok].
 exists w;apply exact_eval;exact ok.
Defined.
Definition positive h j := Checker.attack Op.ProofQuery (code h j)
 (proj1_sig(witness h j))(proj2_sig(witness h j)).
Print Assumptions typed.
Print Assumptions join.
Print Assumptions positive.
Print Assumptions returns.
