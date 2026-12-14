(** A canonical finite sequence of chosen supports. The positive half is
    preferred whenever it is cofinal. Parameters can vary in the object model. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformLogic Require Branch.
From UniformTarget Require Cut.
From ModelChoice Require Virtual Moves.
From ClosedHenkin Require Tails.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation lift P := (frename (weak fsucc) P).
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).

Definition later {n} L (P : formula (S n)) (b : term n) :=
 existential (conjunction (conjunction (Virtual.good L v0) (less_equal (trename fsucc b) v0)) P).
Lemma witness {n} G L (P : formula (S n)) b (gb : derives G (Virtual.good L b)) :
 derives G (Tails.cofinal L P) -> derives G (later L P b).
Proof.
 intro co. apply classical,implication_intro.
 eapply implication_elim; [apply under;exact co|apply (Tails.put _ _ _ b)].
 apply conjunction_intro; [now apply under|]. apply universal_intro,implication_intro,implication_intro.
 match goal with |- derives ?J _ => assert (no : derives J (neg (frename fsucc (later L P b)))) end.
 { apply hypothesis; right;right;left;reflexivity. }
 eapply implication_elim;[exact no|]. match goal with |- derives ?J _ => change (derives J (existential (lift (conjunction (conjunction (Virtual.good L v0) (less_equal (trename fsucc b) v0)) P)))) end.
 apply (existential_intro _ _ _ v0). rewrite Branch.open_fresh.
 apply conjunction_intro;[apply under,here_rule|apply here_rule].
Qed.

Definition gate {n} L (P A : formula (S n)) := Tails.cofinal L (conjunction P A).
Definition step {n} L (P A : formula (S n)) :=
 conjunction P (Branch.choose (frename fsucc (gate L P A)) A (neg A)).
Local Lemma advance {n} G A (d : @derives n G A) : derives (map (frename fsucc) G) (frename fsucc A).
Proof. apply (Moves.proof _ _ d); intros x hx; now apply in_map. Qed.

(** Pointwise implication on all indices is sufficient for monotonicity. *)
Lemma monotone {n} G L (A B : formula (S n))
 (incl : derives G (universal (implication A B))) :
 derives G (Tails.cofinal L A) -> derives G (Tails.cofinal L B).
Proof.
 intro old. apply implication_intro. eapply implication_elim; [apply under; exact old|].
 eapply existential_elim; [apply here_rule|]. rewrite Tails.small_ren.
 apply (Tails.put _ _ _ v0),conjunction_intro; [exact (lhs (here_rule _ _))|].
 apply universal_intro,implication_intro.
 match goal with |- derives ?J _ => set (D:=J) end.
 assert (tail : derives D (conjunction (Virtual.good L v0) (less_equal (trename fsucc v0) v0))) by apply here_rule.
 assert (cell : derives D (Tails.bound L (lift (lift B)) (trename fsucc v0))).
 { rewrite <-(Tails.bound_ren L fsucc (lift B) v0); apply hypothesis;right;left;reflexivity. }
 pose proof (Tails.exclude _ _ _ _ v0 cell (lhs tail) (rhs tail)) as denied.
 rewrite Branch.open_fresh in denied.
 apply implication_intro; eapply implication_elim; [apply under;exact denied|].
 assert (all : derives D (frename fsucc (frename fsucc (universal (implication A B))))).
 { pose proof (advance _ _ (advance _ _ (under _ _ (Tails.small L B) incl))) as f.
   apply under; eapply weakening; [exact f|].
   intros x hx; right; exact hx. }
 pose proof (universal_elim _ _ _ v0 all) as rule.
 cbn [frename] in rule. change (derives D (instantiate (lift (lift (implication A B))) v0)) in rule.
 rewrite Branch.open_fresh in rule. eapply implication_elim; [apply under;exact rule|apply here_rule].
Qed.

Lemma extend {n} G L (P A : formula (S n)) :
 derives G (Tails.cofinal L P) -> derives G (Tails.cofinal L (step L P A)).
Proof.
 intro prior. apply (Branch.cases G (gate L P A)).
 - apply (monotone _ L (conjunction P A)); [|apply here_rule].
   apply universal_intro,implication_intro,conjunction_intro;[exact(lhs(here_rule _ _))|].
   apply (proj2 (Branch.selected_left _ _ _));[right;left;reflexivity|exact(rhs(here_rule _ _))].
 - apply (monotone _ L (conjunction P (neg A))).
   + apply universal_intro,implication_intro,conjunction_intro;[exact(lhs(here_rule _ _))|].
     apply (proj2 (Branch.selected_right _ _ _));[right;left;reflexivity|exact(rhs(here_rule _ _))].
   + eapply disjunction_elim; [apply under;exact(Tails.split _ _ _ A prior)| |apply here_rule].
     apply source_ex_falso; eapply implication_elim; [apply under,here_rule|apply here_rule].
Qed.

Definition history {n} L (P : formula (S n)) (tests : list (formula (S n))) :=
 fold_left (step L) tests P.
Lemma persistent {n} G L (tests : list (formula (S n))) P :
 derives G (Tails.cofinal L P) -> derives G (Tails.cofinal L (history L P tests)).
Proof. revert P; induction tests; intros P prior; [exact prior|apply IHtests,extend,prior]. Qed.
Lemma refine_history {n} G L (tests : list (formula (S n))) P :
 derives G (history L P tests) -> derives G P.
Proof. revert P; induction tests;intros P h;[exact h|exact(lhs(IHtests _ h))]. Qed.

(** A later history satisfies every earlier choice. The gate uses the prefix
    alone, so every continuation reads the same bit with the same parameters. *)
Theorem decision_at {n} G L P (before after : list (formula (S n))) A :
 let prefix := history L P before in
 let subset := history L P (before ++ A::after) in
 derives G (universal (implication subset
   (Branch.choose (frename fsucc (gate L prefix A)) A (neg A)))).
Proof.
 cbv zeta;apply universal_intro,implication_intro.
 unfold history in *; rewrite fold_left_app in *.
 exact (rhs (refine_history _ L after (step L (history L P before) A) (here_rule _ _))).
Qed.

Theorem above {n} G L (tests : list (formula (S n))) (b : term n) :
 derives G (Virtual.good L b) ->
 derives G (later L (history L (equal v0 v0) tests) b).
Proof. intro gb;apply witness;[exact gb|apply persistent,Tails.start]. Qed.
Corollary standard {n} G L (ok : Virtual.standard L) (tests : list (formula (S n))) k :
 derives G (later L (history L (equal v0 v0) tests) (numeral k)).
Proof. apply above,Virtual.all_standard,ok. Qed.

Print Assumptions decision_at.
Print Assumptions above.
Print Assumptions standard.
