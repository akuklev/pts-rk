(** On an old-good successor only the new local search test can fail. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Selector.
From UniformLogic Require Branch.
From UniformTarget Require Cut.
From UniformReadback Require Boundary.
From ModelChoice Require Virtual Moves.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation lhs h := (conjunction_left _ _ _ _ h).
Local Abbreviation rhs h := (conjunction_right _ _ _ _ h).
Local Abbreviation mp a b := (implication_elim _ _ _ _ a b).

Theorem extend L {n} G (g:term n) (past:derives G(Virtual.good L g))
 (old:derives G(Selector.good(successor g))) (local:derives G(Virtual.test L(successor g))) :
 derives G(Virtual.good L(successor g)).
Proof.
 apply conjunction_intro;[exact old|]. apply universal_intro,implication_intro.
 pose(x:=@variable (S n) fzero). pose(b:=trename fsucc g).
 match goal with |- derives ?J _ => assert(lifted:Moves.include G J fsucc) by
   (intros A ha;right;now apply in_map) end.
 pose proof(Moves.proof _ _ past _ _ _ lifted) as p. rewrite Virtual.good_ren in p.
 pose proof(Moves.proof _ _ old _ _ _ lifted) as o. rewrite Cut.rename_good in o.
 pose proof(Moves.proof _ _ local _ _ _ lifted) as l. rewrite Virtual.test_ren in l.
 eapply disjunction_elim;[exact(Boundary.gap _ b x (lhs p))| |].
 - eapply Virtual.below;[apply under;exact p|apply here_rule].
 - assert(E:derives _ (equal x (successor b))) by
    (eapply Boundary.antisymmetric;[apply under;exact o|apply under,here_rule|apply here_rule]).
   assert(I:forall t:term (S n),instantiate(Virtual.test L(variable fzero))t=Virtual.test L t).
   { intro t;unfold instantiate;now rewrite Virtual.test_sub. }
   match goal with |- derives ?J _ => change(derives J (Virtual.test L x)) end;rewrite <-I;eapply equality_replace;
     [apply eq_sym_rule;exact E|rewrite I;apply under;exact l].
Qed.

Theorem exact_stop L {n} G (g:term n) :
 derives G(iff(Virtual.stop L g)
   (conjunction (Virtual.good L g)
     (disjunction(Selector.boundary g)(neg(Virtual.test L(successor g)))))).
Proof.
 apply conjunction_intro;apply implication_intro.
 - pose(h:=here_rule G (Virtual.stop L g)).
   apply conjunction_intro;[exact(lhs h)|].
   apply(Branch.cases _ (Selector.good(successor g))).
   + apply disjunction_right,implication_intro;eapply implication_elim;[apply under,under;exact(rhs h)|].
     apply extend;[apply under,under;exact(lhs h)|apply under,here_rule|apply here_rule].
   + apply disjunction_left,conjunction_intro;[apply under;exact(lhs(lhs h))|apply here_rule].
 - match goal with |- derives (?B::?J) _ => pose proof(here_rule J B)as h end.
   apply conjunction_intro;[exact(lhs h)|].
   eapply disjunction_elim;[exact(rhs h)| |];apply implication_intro.
   + eapply implication_elim;[apply under;exact(rhs(here_rule _ (Selector.boundary g)))|].
     apply (Virtual.old_good L),here_rule.
   + eapply implication_elim;[apply under,here_rule|apply Virtual.local,here_rule].
Qed.
Print Assumptions exact_stop.
