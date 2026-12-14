(** On the original domain, reduction of the requested instance to its
    positive case is reversible. Both implications quantify over all old
    observers, and existential elimination preserves the very same output. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From RankSep Require Import Rules Mask Edges Domain Singleton.
Import FirstOrder FunctionalSyntax ListNotations.
Definition one:=forall_name false 6 7(iffH(member 6 7 4 5)identity).
Definition some_one:=ex 4(ex 5(meet(named false 4 5)one)).
Lemma member_transport H:seq window H identity->seq window H present->seq window H(member 6 7 2 3).
Proof. intros id row n e;exact(move _ _ _ _ _ _ _ (eq_sym_rule _ _ _ (hleft _ _ _ _ id n e))
 (eq_sym_rule _ _ _ (hright _ _ _ _ id n e))(row n e)). Qed.
Local Ltac observe p:=apply(useA window _ (named false 6 7));[apply(take _ _ 7),(take _ _ 6);hyp|hyp].
Lemma same_output :seq window[rows false;present]one.
Proof. intro_all;intro_all;assume;apply hpair;assume.
 - apply(hright _ _ (member 6 7 2 3));apply(useA _ _(member 6 7 4 5));[|hyp].
   apply(hleft _ _ _ (imp match_row(member 6 7 4 5)));observe tt.
 - apply(useA _ _ match_row);[apply(hright _ _(imp(member 6 7 4 5)match_row));observe tt|].
   apply hpair;[apply member_transport;hyp|hyp]. Qed.
Lemma filter_output:seq window[one;present](rows false).
Proof. intro_all;intro_all;assume;apply hpair;assume.
 - apply(have window _ identity);[apply(useA _ _(member 6 7 4 5));[apply(hleft _ _ _ (imp identity(member 6 7 4 5)));observe tt|hyp]|].
   apply hpair;[apply member_transport;hyp|hyp].
 - apply(useA _ _ identity);[apply(hright _ _(imp(member 6 7 4 5)identity));observe tt|apply(hright _ _(member 6 7 2 3));hyp]. Qed.
Lemma recover:seq window[goal false](actual false).
Proof. intros n e;apply classical,implication_intro.
 match goal with |-derives (?M::?J)_=>change(derives(map(read window e)[no(actual false);goal false])(read window e bot))end.
 revert n e;change(seq window[no(actual false);goal false]bot).
 apply(useA _ _(forall_name false 4 5(no(rows false))));[hyp|].
 intro_all;intro_all;assume;assume;apply(useA _ _(actual false));[hyp|apply give,give,pair;hyp].
Qed.
Theorem criterion:seq window[named false 0 1;named false 2 3](iffH(goal false)(imp present some_one)).
Proof. apply hpair;assume.
 - assume;apply(have window _ (actual false));[inherited recover|].
   openw 4 (ex 5(meet(named false 4 5)(rows false)));[hyp|].
   openw 5 (meet(named false 4 5)(rows false));[hyp|].
   apply give,give,pair;[apply(left _ _ _(rows false));hyp|].
   apply(have window _ (rows false));[apply(right _ _(named false 4 5));hyp|inherited same_output].
 - apply(have window _ (actual false));[|inherited(literal false)].
   apply(cases _ _ present);[|inherited(absent false)].
   openw 4 (ex 5(meet(named false 4 5)one));[apply(useA _ _ present);hyp|].
   openw 5 (meet(named false 4 5)one);[hyp|].
   apply give,give,pair;[apply(left _ _ _ one);hyp|].
   apply(have window _ one);[apply(right _ _(named false 4 5));hyp|inherited filter_output].
Qed.
Print Assumptions criterion.
