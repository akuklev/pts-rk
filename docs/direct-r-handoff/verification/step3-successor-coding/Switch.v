(** The finite-branch sentence carries its own stopping witness. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Hw Require Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Choice.
From SelectedModel Require Statement.
From Algebraic Require Admission Selection.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation L := (Choice.law Admission.criterion 18).

Lemma published_requires_old_stop {n} G (p:Hw.Syntax.formula) :
 @derives n G (implication (Selection.sentence p) (Virtual.stopped L)).
Proof.
 apply implication_intro.
 eapply existential_elim; [exact (here_rule _ (Selection.sentence p))|].
 rewrite Virtual.stopped_ren. apply (Virtual.stopping L _ (variable fzero)).
 eapply conjunction_left; apply here_rule.
Qed.

Lemma old_closed_excludes_publication {n} G p :
 @derives n G (implication (Virtual.closed L) (neg (Selection.sentence p))).
Proof.
 apply implication_intro,implication_intro.
 eapply implication_elim.
 - apply (implication_elim _ _ _ _ (conjunction_left _ _ _ _ (Virtual.split_exact L _))).
   apply under,here_rule.
 - apply (implication_elim _ _ _ _ (published_requires_old_stop _ p)),here_rule.
Qed.

Lemma reuse_requires_bridge {n} G (new_stop:formula n) p
 (reuse:derives G(implication new_stop (Selection.sentence p))) :
 derives G (implication new_stop (Virtual.stopped L)).
Proof.
 apply implication_intro.
 apply (implication_elim _ _ _ _ (published_requires_old_stop _ p)).
 eapply implication_elim; [apply under;exact reuse|apply here_rule].
Qed.

Print Assumptions published_requires_old_stop.
Print Assumptions old_closed_excludes_publication.
Print Assumptions reuse_requires_bridge.
