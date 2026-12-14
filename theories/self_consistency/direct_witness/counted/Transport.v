(** On the actual binder conversion, extensional agreement of the raw
    encodings would itself give a closed Bottom. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting DefEq.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck StructuralCodes ContextLookupCodes.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRLogic DirectRCheck.
From DirectWitness Require Import Machine Run Retained Observation.
From DirectBinder Require Import Cursor.
From DirectAlgebra Require Import Algebra Published.
From DirectSymbolic Require Import Agreement.
From DirectSubtraction Require Import Folds.
From DirectCounted Require Import Binder Checker.
From DirectBinary Require Import Language.
Import Core CommonCodes Structural ListNotations.
Definition codes_changed h := Cursor.raw(ContextLookupCodes.encode_ctx(Binder.context h & Binder.domain h)).
Definition codes_new h := Cursor.raw(ContextLookupCodes.encode_ctx(Binder.context h & @𝓤 nat 1 0)).
Lemma distinct h : codes_changed(S h)<>codes_new(S h).
Proof. discriminate. Qed.
Definition comparison {n} (l r:Term nat n) := app(app(lift_closed Folds.family)l)r.
Definition lower := Run.compile_open(napps(NClosed Folds.to_addresses)[NVar 0;NVar 1]).
Lemma open_lower : Typed(Algebra.context 7)lower
 (Arrow(comparison(Run.variable 0)(Run.variable 1))(Agreement.comparison(Run.variable 0)(Run.variable 1))).
Proof. eapply(HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity]. Qed.
Definition refute l r (E:l<>r) : Agreement.evidence
 (Arrow(comparison(Algebra.quote l)(Algebra.quote r))Bottom).
Proof.
 pose proof(typing_replace _ _ _ open_lower 0 ε(fun i=>Algebra.values [l;r](Run.number i))) as T.
 specialize(T ltac:(intro i;rewrite Algebra.lookup,replace_lift_closed,lift_closed_zero;apply Algebra.quote_typed)).
 unfold comparison,Agreement.comparison in T;rewrite replace_arrow in T;repeat rewrite replace_application in T;
 repeat rewrite replace_lift_closed in T.
 destruct(Agreement.reject l r E) as [g G]. eexists;eapply Published.chain;[|exact T|exact G].
 unfold comparison;rewrite lift_closed_zero.
 assert(F:Typed ε Folds.family(Arrow Algebra.cell(Arrow Algebra.cell(𝓤 4)))) by exact Folds.rank.
 eapply arrow_application;[eapply arrow_application;[exact F|apply Algebra.quote_typed]|apply Algebra.quote_typed].
Defined.
Definition reject h := refute _ _ (distinct h).
Definition control h j := Checker.attack Op.ProofQuery (Check.quote(Binder.source(S h)j))
 (proj1_sig(Binder.witness(S h)j))(proj2_sig(Binder.witness(S h)j)).
Print Assumptions refute.
Print Assumptions reject.
Print Assumptions control.
