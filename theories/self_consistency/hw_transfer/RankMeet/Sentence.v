(** Compare the construction with the actual translation of the original
    three-line Hw proof. The two arithmetic premises are local to its operands. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From RankSep Require Import Rules Domain Edges.
From RankSep Require Sentences.
From RankMeet Require Source.
From RankMeet Require Import Least Endpoint.
Import FirstOrder FunctionalSyntax ListNotations.
Definition quant P:=forall_name true 0 1(forall_name true 2 3 P).
Definition local:=meet winner deletion.
Theorem arithmetic:seq window[quant local](quant goal).
Proof. intro_all;intro_all;assume;intro_all;intro_all;assume.
 apply(have window _ local).
 { apply(useA _ _(named true 2 3));[apply(take _ _ 3),(take _ _ 2);
   apply(useA _ _(named true 0 1));[apply(take _ _ 1),(take _ _ 0);hyp|hyp]|hyp]. }
 apply(have window _ actual);[|inherited literal].
 apply(have window _ winner);[apply(left _ _ _ deletion);hyp|].
 apply(have window _ deletion);[apply(right _ _ winner);hyp|inherited from_arithmetic].
Qed.
Definition premise:formula 0:=read window empty(quant local).
Theorem fixed_domain:derives [] (implication premise(Sentences.sentence true Source.claim)).
Proof. apply implication_intro;exact(arithmetic 0 empty). Qed.
Print Assumptions fixed_domain.
