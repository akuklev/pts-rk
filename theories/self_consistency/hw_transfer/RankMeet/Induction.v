(** The numerical search assumption can be expressed as ordinary bounded
    strong induction. Its predicate says that a scalar fails to cover the
    required bits. The induction statement contains no selected code. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From RankSep Require Import Rules Domain Edges Singleton.
From RankMeet Require Import Least Finite Endpoint Diagnostic Sentence.
Import FirstOrder FunctionalSyntax ListNotations.
Definition earlier:=bounded 10(V 4)(imp(no(leq 4 10))(no(cover 10))).
Definition step:=bounded 4(V 2)(imp earlier(no(cover 4))).
Definition course:=imp step(bounded 4(V 2)(no(cover 4))).
Lemma below_base:seq window[leq 10 4;leq 4 2;named true 2 3](leq 10 2).
Proof. intros n e.
 match goal with |-derives(map _ ?H)_=>pose(a:=mem window H (named true 2 3)ltac:(cbn;tauto)_ e);
 pose(v:=mem window H (leq 4 2)ltac:(cbn;tauto)_ e);pose(t:=mem window H (leq 10 4)ltac:(cbn;tauto)_ e)end.
 rewrite read_name in a by discriminate;exact(Cut.below_twice _ (e 2)(e 4)(e 10)(admitted_good _ _ _ a)v t).
Qed.
Lemma no_earlier:seq window[minimum;leq 4 2;named true 2 3]earlier.
Proof. intro_all;assume;assume;assume.
 apply(useA _ _(leq 4 10));[hyp|apply(useA _ _(cover 10));[apply(useA _ _(leq 10 2));[apply(take _ _ 10);hyp|inherited below_base]|hyp]].
Qed.
Theorem least_induces:seq window[winner;named true 2 3]course.
Proof. openw 4 guard;[hyp|assume;apply falseE].
 apply(have window _ (leq 4 2));[apply(left _ _ _ (meet(cover 4)minimum));hyp|].
 apply(have window _ minimum);[apply(right _ _(cover 4)),(right _ _(leq 4 2));hyp|].
 apply(useA _ _(cover 4));[apply(useA _ _ earlier);[apply(useA _ _(leq 4 2));[apply(take _ _ 4);hyp|hyp]|inherited no_earlier]|
 apply(left _ _ _ minimum),(right _ _(leq 4 2));hyp].
Qed.
Lemma no_min_step:seq window[descent]step.
Proof. intro_all;assume;assume;assume.
 openw 10 (meet(leq 10 4)(meet(no(leq 4 10))(cover 10))).
 { apply(useA _ _(cover 4));[apply(useA _ _(leq 4 2));[apply(take _ _ 4);hyp|hyp]|hyp]. }
 apply(useA _ _(cover 10)).
 - apply(useA _ _ (no(leq 4 10)));[apply(useA _ _ (leq 10 4));[apply(take _ _ 10);hyp|
   apply(left _ _ _ (meet(no(leq 4 10))(cover 10)));hyp]|apply(left _ _ _ (cover 10)),(right _ _(leq 10 4));hyp].
 - apply(right _ _(no(leq 4 10))),(right _ _(leq 10 4));hyp.
Qed.
Theorem find_least:seq window[course;named true 2 3]winner.
Proof. apply classical_seq;apply(have window _ descent);[inherited descends|].
 apply(have window _ (bounded 4(V 2)(no(cover 4))));[apply(useA _ _ step);[hyp|inherited no_min_step]|].
 intros n e;match goal with |-derives(map _ ?H)_=>pose(r:=mem window H (bounded 4(V 2)(no(cover 4)))ltac:(cbn;tauto)_ e);
 pose(a:=mem window H (named true 2 3)ltac:(cbn;tauto)_ e)end.
 rewrite read_name in a by discriminate.
 pose(t:=all_at window _ e 4 (imp(leq 4 2)(no(cover 4)))(e 2)r).
 exact(implication_elim _ _ _ _ (implication_elim _ _ _ _ t(Cut.reflexive _ _ (admitted_good _ _ _ a)))(feasible _ e)).
Qed.
Definition bill:=meet course deletion.
Theorem decision:derives [] (implication(read window empty(quant bill))(RankSep.Sentences.sentence true RankMeet.Source.claim)).
Proof.
 assert(s:seq window[quant bill](quant goal)).
 { intro_all;intro_all;assume;intro_all;intro_all;assume.
   apply(have window _ bill).
   { apply(useA _ _(named true 2 3));[apply(take _ _ 3),(take _ _ 2);
     apply(useA _ _(named true 0 1));[apply(take _ _ 1),(take _ _ 0);hyp|hyp]|hyp]. }
   apply(have window _ course);[apply(left _ _ _ deletion);hyp|].
   apply(have window _ deletion);[apply(right _ _ course);hyp|].
   apply(have window _ winner);[inherited find_least|].
   apply(have window _ actual);[inherited from_arithmetic|inherited literal]. }
 apply implication_intro;exact(s 0 empty).
Qed.
Print Assumptions find_least.
Print Assumptions least_induces.
Print Assumptions decision.
