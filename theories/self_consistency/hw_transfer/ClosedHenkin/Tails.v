(** Finite decisions on the good cut. A support is small when some good
    threshold excludes it at every later good index. P can have parameters. *)
From Stdlib Require Import Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require Branch.
From UniformTarget Require Cut.
From ModelChoice Require Virtual Moves.
Import ListNotations FirstOrder FunctionalSyntax.

Local Abbreviation v0 := (variable fzero).
Local Abbreviation shift := (trename fsucc).
Local Abbreviation lift P := (frename (weak fsucc) P).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).

Definition bound {n} L (P : formula (S n)) (b : term n) :=
 conjunction (Virtual.good L b)
   (universal (implication (conjunction (Virtual.good L v0) (less_equal (shift b) v0)) (neg P))).
Definition small {n} L (P : formula (S n)) := existential (bound L (lift P) v0).
Definition cofinal {n} L (P : formula (S n)) := neg (small L P).

Lemma bound_ren {n m} L (r : Fin n -> Fin m) P b :
 frename r (bound L P b) = bound L (frename (weak r) P) (trename r b).
Proof. unfold bound,neg; cbn [frename trename]; now rewrite !Virtual.good_ren,Cut.lift_rename. Qed.
Lemma put {n} G L (P : formula (S n)) b : derives G (bound L P b) -> derives G (small L P).
Proof.
 intro hit. apply (existential_intro _ _ _ b).
 unfold instantiate,bound,neg; cbn [fsubst tsubst].
 rewrite !Virtual.good_sub, Language.lift_tm; cbn [lift_sub fin_match].
 replace (fsubst (lift_sub (fin_match b variable)) (lift P)) with P; [exact hit|].
 symmetry; apply Branch.cancel_formula; intro i; dependent elimination i; reflexivity.
Qed.
Lemma exclude {n} G L (P : formula (S n)) b t :
 derives G (bound L P b) -> derives G (Virtual.good L t) -> derives G (less_equal b t) ->
 derives G (neg (instantiate P t)).
Proof.
 intros hit gt le. pose proof (universal_elim _ _ _ t (rhs hit)) as all.
 unfold instantiate in *; cbn [fsubst tsubst] in all; rewrite Virtual.good_sub,instance_shift_term in all.
 eapply implication_elim; [exact all|apply conjunction_intro; assumption].
Qed.

Local Lemma advance {n} G A (d : @derives n G A) : derives (map (frename fsucc) G) (frename fsucc A).
Proof. apply (Moves.proof _ _ d); intros x hx; now apply in_map. Qed.

Lemma merge_at {n} G L (P A : formula (S n)) b c d
 (one : derives G (bound L (conjunction P A) b))
 (two : derives G (bound L (conjunction P (neg A)) c))
 (gd : derives G (Virtual.good L d)) (bd : derives G (less_equal b d)) (cd : derives G (less_equal c d)) :
 derives G (bound L P d).
Proof.
 apply conjunction_intro; [exact gd|]. apply universal_intro,implication_intro,implication_intro.
 match goal with |- derives ?J _ => set (D:=J) end.
 assert (tail : derives D (conjunction (Virtual.good L v0) (less_equal (shift d) v0))) by (apply under,here_rule).
 assert (hb : derives D (less_equal (shift b) v0)).
 { apply (Cut.below_twice _ _ (shift d) _ (lhs (lhs tail)) (rhs tail)).
   exact (under _ _ _ (under _ _ _ (advance _ _ bd))). }
 assert (hc : derives D (less_equal (shift c) v0)).
 { apply (Cut.below_twice _ _ (shift d) _ (lhs (lhs tail)) (rhs tail)).
   exact (under _ _ _ (under _ _ _ (advance _ _ cd))). }
 pose proof (advance _ _ one) as one'. pose proof (advance _ _ two) as two'.
 rewrite bound_ren in one',two'.
 pose proof (exclude D L _ (shift b) v0 (under _ _ _ (under _ _ _ one')) (lhs tail) hb) as pos.
 pose proof (exclude D L _ (shift c) v0 (under _ _ _ (under _ _ _ two')) (lhs tail) hc) as negcase.
 rewrite !Branch.open_fresh in pos,negcase.
 apply (Branch.cases D A); eapply implication_elim; [apply under;exact pos| |apply under;exact negcase|];
 apply conjunction_intro; [apply under,here_rule|apply here_rule|apply under,here_rule|apply here_rule].
Qed.

Local Lemma merge_bounds {n} G L (P A : formula (S n)) b c :
 derives G (bound L (conjunction P A) b) -> derives G (bound L (conjunction P (neg A)) c) ->
 derives G (small L P).
Proof.
 intros one two. eapply disjunction_elim;[exact (Cut.compare_at G b c (lhs (lhs one)))| |].
 - apply (put _ _ _ b), (merge_at _ _ _ A b c b);try (apply under;assumption).
   + apply under;exact(lhs one).
   + apply under;apply Cut.reflexive;exact(lhs (lhs one)).
   + apply here_rule.
 - apply (put _ _ _ c), (merge_at _ _ _ A b c c);try (apply under;assumption).
   + apply under;exact(lhs two).
   + apply here_rule.
   + apply under;apply Cut.reflexive;exact(lhs (lhs two)).
Qed.

Lemma small_ren {n m} L (r : Fin n -> Fin m) P :
 frename r (small L P) = small L (frename (weak r) P).
Proof.
 unfold small; cbn [frename]; rewrite bound_ren; f_equal; f_equal.
 transitivity (frename (fun i => weak (weak r) (weak fsucc i)) P).
 - apply Moves.form_comp; reflexivity.
 - symmetry; apply Moves.form_comp; intro i; dependent elimination i; reflexivity.
Qed.

Lemma merge {n} G L (P A : formula (S n)) :
 derives G (small L (conjunction P A)) -> derives G (small L (conjunction P (neg A))) ->
 derives G (small L P).
Proof.
 intros pos minus. eapply existential_elim; [exact pos|]. rewrite small_ren.
 pose proof (advance _ _ minus) as h. rewrite small_ren in h.
 eapply existential_elim; [apply under;exact h|]. rewrite small_ren.
 apply (merge_bounds _ _ _ (lift (lift A)) (shift v0) v0); [|apply here_rule].
 match goal with |- derives ?J _ => change (derives J (bound L (lift (lift (conjunction P A))) (shift v0))) end. rewrite <-(bound_ren L fsucc (lift (conjunction P A)) v0). apply hypothesis;right;left;reflexivity.
Qed.
Theorem split {n} G L (P A : formula (S n)) :
 derives G (cofinal L P) ->
 derives G (disjunction (cofinal L (conjunction P A)) (cofinal L (conjunction P (neg A)))).
Proof.
 intro prior. apply (Branch.cases G (small L (conjunction P A))).
 - apply disjunction_right,implication_intro. eapply implication_elim; [apply under,under;exact prior|].
   apply (merge _ L P A);[apply under,here_rule|apply here_rule].
 - apply disjunction_left,here_rule.
Qed.

(** Number of tests is external. Each disjunction and each quantifier over
    thresholds belongs to the source deduction in functional R. *)
Fixpoint choices {n} L (P : formula (S n)) (tests : list (formula (S n))) :=
 match tests with
 | [] => cofinal L P
 | A::rest => disjunction (choices L (conjunction P A) rest)
                           (choices L (conjunction P (neg A)) rest)
 end.
Theorem finite_decisions {n} G L (P : formula (S n)) tests :
 derives G (cofinal L P) -> derives G (choices L P tests).
Proof.
 revert G P; induction tests as [|A rest ih]; intros G P prior; [exact prior|].
 eapply disjunction_elim; [exact (split _ _ _ A prior)|apply disjunction_left|apply disjunction_right];
 apply ih,here_rule.
Qed.

Theorem start {n} G L : @derives n G (cofinal L (equal v0 v0)).
Proof.
 apply implication_intro. eapply existential_elim;[apply here_rule|].
 pose (b:=@variable (S n) fzero).
 match goal with |- derives (?B::?J) _ => pose proof (here_rule J B) as h end.
 pose proof (exclude _ _ _ b b h (lhs h) (Cut.reflexive _ _ (lhs (lhs h)))) as no.
 eapply implication_elim;[exact no|apply equality_refl].
Qed.
Corollary on_cut {n} G L (tests : list (formula (S n))) :
 derives G (choices L (equal v0 v0) tests).
Proof. apply finite_decisions,start. Qed.

Print Assumptions split.
Print Assumptions on_cut.
