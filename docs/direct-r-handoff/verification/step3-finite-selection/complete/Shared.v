From Stdlib Require Import Lists.List.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories.
From Fragments Require CodedFragments.
From Uniform Require Import Language.
From ModelChoice Require Virtual Choice.
From ModelQuery Require World Syntax.
From OrdinalTable Require Binders.
From TableHierarchy Require Language.
From SelectedModel Require Statement.
From ModelPacking Require Registers.
From RankCountermodel Require Eventual Split Cofinal.
From Algebraic Require Admission Domain Selection Lines Prefix Complete.
Import ListNotations FirstOrder FunctionalSyntax.
Module T := Hw.Theories.
Module L := TableHierarchy.Language.
Local Abbreviation stop := (Virtual.stopped (Choice.law Admission.criterion 18)).
Local Abbreviation truth p := (Registers.later (L.sentence p)).
Local Abbreviation publish F := (Statement.assertion Admission.criterion 18 F).

Definition enum_line i :=
 match CodedFragments.axiom_at i with Some p => truth p | None => Eq (N 0) (N 0) end.
Definition body k := fold_right Both (Eq (N 0) (N 0)) (map enum_line (seq 0 (S k))).

Lemma all_tags : forall n G (b:term n) xs, Admission.report G b xs ->
 forall t p, T.axiom_formula T.THFinite t=Some p -> Lines.valid (Domain.world G xs) p.
Proof. exact Complete.axioms. Qed.

(** Fix the winner once, then choose the physical index, world and live assignment. *)
Lemma open_enumerated {n} G (b:term n) xs (choice:Admission.report G b xs) i p
 (indexed:CodedFragments.axiom_at i=Some p) j (mv:World.move (Domain.world G xs) j)
 v fresh env (frame:Lines.frame j v) (live:forall u,env u<fresh)
 (fit:forall u,World.proves j(ModelQuery.Syntax.cap j 0 (Binders.slot v (env u)))) :
 World.proves j (Binders.read v (L.interpret p fresh env)).
Proof.
 destruct (proj2 (CodedFragments.enumerates p) (ex_intro _ i indexed)) as [t ok].
 exact (all_tags n G b xs choice t p ok j mv v fresh env frame live fit).
Qed.

Lemma same_choice k : @derives 0 [] (implication stop (publish (body k))).
Proof. exact (Complete.prefix k). Qed.

Lemma any_checked cert p (ok:Hilbert.check (T.axiom_formula T.THFinite) cert p=true) :
 @derives 0 [] (implication stop (publish (truth p))).
Proof. exact (Complete.from_lines cert p ok). Qed.

Lemma open_checked {n} G (b:term n) xs (choice:Admission.report G b xs) cert p
 (ok:T.check_proof T.THFinite cert p=true) : Lines.valid (Domain.world G xs) p.
Proof.
 apply (Lines.replay (T.axiom_formula T.THFinite) _ cert p); [|exact ok].
 intros t q _ accepted. exact (all_tags n G b xs choice t q accepted).
Qed.

Lemma split_prefix k : exists K, forall i, K<i -> Eventual.dne ->
 Split.sat (Cofinal.code i) Split.origin stop /\
 Split.sat (Cofinal.code i) Split.origin (publish (body k)).
Proof. exact (Complete.exercised k). Qed.

Print Assumptions all_tags.
Print Assumptions open_enumerated.
Print Assumptions same_choice.
Print Assumptions any_checked.
Print Assumptions open_checked.
Print Assumptions split_prefix.
