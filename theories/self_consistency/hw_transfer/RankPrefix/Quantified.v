(** The actual Hw separation instance {x in a | some z belongs to x and b}.
    Its existential is interpreted on the same names as the outer quantifiers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories Hilbert ProofCode.
From RankSep Require Import Rules Mask Edges Domain Filter Singleton.
From RankMeet Require Import Rows Least.
From RankPrefix Require Bank Policy Patterns Collect Contact Sentences.
Import FirstOrder FunctionalSyntax ListNotations.
Module H:=Hw.Syntax.
Definition base:=H.Var 0.
Definition predicate:=H.Ex(H.And(Theories.mem(H.Var 0)(H.Var 1))(Theories.mem(H.Var 0)(H.Var 3))).
Definition tag:=Theories.HSep base predicate.
Definition law:=Theories.separation_formula base predicate.
Definition claim:=H.All(H.All law).
Definition lines:=Hilbert.gen_certificate (Hilbert.gen_certificate (Hilbert.ax_certificate tag law) law)(H.All law).
Theorem checked T (allowed:T=Theories.TH \/ T=Theories.THFinite):
 Theories.check_proof T lines claim=true /\
 ProofCode.check_code_for T claim(ProofCode.encode_packet_code(ProofCode.Packet T claim lines))=true.
Proof. destruct allowed as [->| ->];split;try reflexivity;rewrite ProofCode.check_code_encode;reflexivity. Qed.

Local Abbreviation C:=(Bank.condition Bank.palette).
Local Abbreviation target:=(Policy.required Patterns.overlap 6).
Local Abbreviation bits:=(Policy.exact_bits Patterns.overlap).
Local Abbreviation source_rows:=(andH(member 6 7 2 3)Contact.seen).
Definition rows:=forall_name true 6 7(iffH(member 6 7 4 5)source_rows).
Lemma read_rows:seq C[bits;named true 4 5;named true 2 3;named true 0 1]rows.
Proof.
 intro_all;intro_all;assume;apply hpair;assume.
 - apply(have C _ target).
   { apply(useA _ _(digit 6 4));[apply(left _ _ _(imp target(digit 6 4))),(take _ _ 6);hyp|].
     apply(Contact.visible _ 6 7 4 5 ltac:(discriminate) ltac:(discriminate));hyp. }
   apply hpair.
   + apply(Contact.positive _ 6 7 2 3 ltac:(discriminate) ltac:(discriminate));[hyp|hyp|apply(left _ _ _ (Bank.common 6 0));hyp].
   + apply(have C _ Contact.raw);[|inherited Contact.witness].
     match goal with |-seq _ ?J _=>exact(fun n e=>right C J (digit 6 2)(Bank.common 6 0)(mem C J target ltac:(cbn;tauto)) n e)end.
 - apply(Contact.positive _ 6 7 4 5 ltac:(discriminate) ltac:(discriminate));[hyp|hyp|].
   apply(useA _ _ target);[apply(right _ _ (imp(digit 6 4)target)),(take _ _ 6);hyp|].
   apply pair.
   + apply(Contact.visible _ 6 7 2 3 ltac:(discriminate) ltac:(discriminate));[hyp|hyp|apply(hleft _ _ _ Contact.seen);hyp].
   + apply(have C _ Contact.seen);[apply(hright _ _ (member 6 7 2 3));hyp|].
     apply(have C _ Contact.raw);[inherited Contact.recover|intros n e;apply Robinson.FiniteFold.here_rule].
Qed.
Definition actual:=ex 4(ex 5(meet(named true 4 5)rows)).
Theorem make:seq C[named true 2 3;named true 0 1]actual.
Proof.
 openw 4 (meet(leq 4 2)bits);[inherited(Policy.collect Patterns.overlap Bank.palette (or_intror(or_introl eq_refl)))|].
 apply(have C _ (leq 4 2));[apply(left _ _ _ bits);hyp|].
 openw 5 (named true 4 5);[inherited Collect.rank|].
 apply give,give,pair;[hyp|apply(have C _ bits);[apply(right _ _(leq 4 2));hyp|inherited read_rows]].
Qed.
Theorem successor:derives [](Sentences.sentence claim).
Proof.
 assert(s:seq C[](RankSep.Preserve.quantified true(no(forall_name true 4 5(no rows))))).
 { intro_all;intro_all;assume;intro_all;intro_all;assume.
   apply(have C _ actual);[inherited make|].
   assume;openw 4(ex 5(meet(named true 4 5)rows));[hyp|].
   openw 5(meet(named true 4 5)rows);[hyp|].
   apply(useA _ _ rows);[apply(useA _ _(named true 4 5));[apply(take _ _ 5),(take _ _ 4);hyp|apply(left _ _ _ rows);hyp]|apply(right _ _(named true 4 5));hyp]. }
 exact(s 0 Uniform.Language.empty).
Qed.
Theorem joint:derives [](conjunction(Sentences.mixed claim)
 (conjunction(Sentences.mixed RankMeet.Source.claim)(conjunction(Sentences.mixed SeparationTest.Source.claim)
 (conjunction(Sentences.mixed(RankExt.Sentences.claim false))(Sentences.mixed(RankExt.Sentences.claim true)))))).
Proof. apply conjunction_intro;[apply(Sentences.from_lines lines);[exact(proj1(checked _ (or_intror eq_refl)))|exact successor]|exact Sentences.joint]. Qed.
Print Assumptions checked.
Print Assumptions make.
Print Assumptions successor.
Print Assumptions joint.
