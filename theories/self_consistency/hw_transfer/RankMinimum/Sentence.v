(** Publish the least exact cover through the original rank-name and Hw
    quantifiers, with the classical premise confined to semantic soundness. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Uniform Require Import Language.
From RankSep Require Import Rules Domain Edges Singleton.
From RankMeet Require Import Least Endpoint.
From RankMeet Require Sentence Source.
From RankMinimum Require Import Segments Semantics InitialMeet Sound.
Import FirstOrder FunctionalSyntax ListNotations.

Lemma publish : seq window [chosen;named true 2 3;named true 0 1] goal.
Proof.
 apply(have window _ collected).
 - openw 4 (meet(leq 4 2)(meet exact_bits minimum));[hyp|].
   apply give,pair;[apply(left _ _ _ (meet exact_bits minimum));hyp|apply(left _ _ _ minimum),(right _ _(leq 4 2));hyp].
 - apply(have window _ actual);[inherited install|inherited literal].
Qed.
Definition premise : formula 0 := read window empty(RankMeet.Sentence.quant chosen).
Lemma implication_to_Hw: derives [] (implication premise(RankSep.Sentences.sentence true Source.claim)).
Proof.
 assert(d:seq window [RankMeet.Sentence.quant chosen](RankMeet.Sentence.quant goal)).
 { intro_all;intro_all;assume;intro_all;intro_all;assume.
   apply(have window _ chosen);[|inherited publish].
   apply(useA _ _(named true 2 3));[apply(take _ _ 3),(take _ _ 2);
     apply(useA _ _(named true 0 1));[apply(take _ _ 1),(take _ _ 0);hyp|hyp]|hyp]. }
 apply implication_intro;exact(d _ empty).
Qed.
Definition nil_env {M}:Fin 0->carrier M:=fun i=>match i with end.
Theorem intersection {M}(arith:ambient M) D (cut:@initial M D)(classical:dne):
 sat D nil_env(RankSep.Sentences.sentence true RankMeet.Source.claim).
Proof.
 apply(sound arith D cut classical _ _ implication_to_Hw nil_env (fun i:Fin 0=>match i with end)
   ltac:(intros p h;contradiction)).
 unfold premise,RankMeet.Sentence.quant,forall_name;cbn [read sat].
 intros b db k dk admitted_b a da h dh admitted_a.
 set(e:=up(up(up(up (@empty 0)0)1)2)3).
 set(r:=fin_match h(fin_match a(fin_match k(fin_match b(@nil_env M))))).
 apply(at_names arith D cut r e).
 - exact da.
 - exact db.
 - rewrite <-(read_name true e 2 3) by discriminate;exact admitted_a.
Qed.
Print Assumptions implication_to_Hw.
Print Assumptions intersection.
