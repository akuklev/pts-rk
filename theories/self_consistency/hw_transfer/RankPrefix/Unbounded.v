(** Separate by the unbounded two-step predicate inside the final domain.
    When its highest rank is the base rank, intersect with the preceding
    complete level. When a higher rank exists, the base itself is the answer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories Hilbert ProofCode.
From Robinson Require Import FiniteFold.
From RankSep Require Import Rules Mask Edges Domain Filter Singleton.
From RankMeet Require Import Rows Least Endpoint.
From RankPrefix Require Bank TopGeometry Chain Publication Sentences Quantified Escape.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation C:=(Bank.condition Bank.palette).
Definition selects:=andH(member 4 5 0 1)Chain.sees.
Definition matches y r:=forall_name true 4 5(iffH(member 4 5 y r)selects).
Definition actual:=ex 2(ex 3(meet(named true 2 3)(matches 2 3))).
Definition all_members:=forall_name true 4 5(imp(member 4 5 0 1)Chain.sees).
Definition common:=andH(member 4 5 0 1)(member 4 5 12 12).
Definition both:=forall_name true 4 5(iffH(member 4 5 2 3)common).
Definition intersected:=ex 2(ex 3(meet(named true 2 3)both)).
Lemma intersection:seq C[named true 12 12;named true 0 1]intersected.
Proof.
 intros n e;pose(f:=fun j=>match j with 0|1=>e 12|2=>e 0|_=>e 1 end).
 apply(supply C _ f _ _ Publication.actual);constructor;[|constructor;[|constructor]];
 rewrite Bank.read_name by discriminate.
 - pose(nm:=mem C [named true 12 12;named true 0 1](named true 0 1)(or_intror(or_introl eq_refl))n e);rewrite Bank.read_name in nm by discriminate;exact nm.
 - pose(nm:=mem C [named true 12 12;named true 0 1](named true 12 12)(or_introl eq_refl)n e);rewrite Bank.read_name in nm by discriminate;exact nm.
Qed.
Lemma whole:seq C[all_members;named true 0 1]actual.
Proof.
 apply(have C _ (matches 0 1)).
 { intro_all;intro_all;assume;apply hpair;assume;[apply hpair;[hyp|]|apply(hleft _ _ _ Chain.sees);hyp].
   apply(useA _ _(member 4 5 0 1));[apply(useA _ _(named true 4 5));[apply(take _ _ 5),(take _ _ 4);hyp|hyp]|hyp]. }
 intros n e;apply(ex_at C _ e 2 _ (e 0)),(ex_at C _ _ 3 _ (e 1)),conjunction_intro.
 - rewrite Bank.read_name by discriminate. match goal with |-derives(map _ ?H)_=>pose(v:=mem C H (named true 0 1)ltac:(cbn;tauto)n e)end.
   rewrite Bank.read_name in v by discriminate;exact v.
 - apply here_rule.
Qed.
Lemma high:seq C[Chain.top;named true 0 1]actual.
Proof. openw 10(ex 11(meet(named true 10 11)(TopGeometry.strict 1 11)));[hyp|].
 openw 11(meet(named true 10 11)(TopGeometry.strict 1 11));[hyp|].
 apply(have C _ all_members);[|inherited whole].
 intro_all;intro_all;assume;assume.
 apply(have C _ (named true 10 11));[apply(left _ _ _(TopGeometry.strict 1 11));hyp|].
 apply(have C _ (TopGeometry.strict 1 11));[apply(right _ _(named true 10 11));hyp|inherited Chain.elevated].
Qed.
Lemma empty:seq C[no TopGeometry.available;named true 0 1]actual.
Proof. apply(have C _ all_members);[|inherited whole].
 intro_all;intro_all;assume;assume;apply falseE;apply(useA _ _ TopGeometry.available);[hyp|inherited TopGeometry.expose].
Qed.
Ltac at_rows H:=apply(useA C _ (named true 4 5));[apply(take C _ 5),(take C _ 4);hyp|hyp].
Lemma compare:seq C[both;Chain.below;Chain.floor;named true 12 12;named true 0 1](matches 2 3).
Proof. intro_all;intro_all;assume;apply hpair;assume.
 - apply(have C _ common).
   { apply(useA _ _(member 4 5 2 3));[apply(hleft _ _ _ (imp common(member 4 5 2 3)));at_rows tt|hyp]. }
   apply hpair;[apply(hleft _ _ _(member 4 5 12 12));hyp|].
   apply(have C _ (member 4 5 12 12));[apply(hright _ _(member 4 5 0 1));hyp|inherited Chain.from_floor].
 - apply(useA _ _ common);[apply(hright _ _ (imp(member 4 5 2 3)common));at_rows tt|].
   apply hpair;[apply(hleft _ _ _ Chain.sees);hyp|].
   apply(have C _ Chain.sees);[apply(hright _ _(member 4 5 0 1));hyp|inherited Chain.to_floor].
Qed.
Lemma maximal:seq C[TopGeometry.available;no Chain.top;named true 0 1]actual.
Proof. openw 12(meet(named true 12 12)Chain.floor);[hyp|].
 apply(have C _ (named true 12 12));[apply(left _ _ _ Chain.floor);hyp|].
 apply(have C _ Chain.floor);[apply(right _ _(named true 12 12));hyp|].
 apply(have C _ Chain.below);[inherited Chain.ceiling|].
 apply(have C _ intersected);[inherited intersection|].
 openw 2(ex 3(meet(named true 2 3)both));[hyp|]. openw 3(meet(named true 2 3)both);[hyp|].
 apply give,give,pair;[apply(left _ _ _ both);hyp|].
 apply(have C _ both);[apply(right _ _(named true 2 3));hyp|inherited compare].
Qed.
Theorem select:seq C[named true 0 1]actual.
Proof. apply(cases _ _ Chain.top);[inherited high|apply(cases _ _ TopGeometry.available);[inherited maximal|inherited empty]]. Qed.
Definition claim:=Hw.Syntax.All Escape.law.
Definition tag:=Theories.HSep(Hw.Syntax.Var 0) Escape.predicate.
Definition lines:=Hilbert.gen_certificate(Hilbert.ax_certificate tag Escape.law)Escape.law.
Theorem checked T (allowed:T=Theories.TH \/ T=Theories.THFinite):
 Theories.check_proof T lines claim=true /\
 ProofCode.check_code_for T claim(ProofCode.encode_packet_code(ProofCode.Packet T claim lines))=true.
Proof. destruct allowed as[->| ->];split;try reflexivity;rewrite ProofCode.check_code_encode;reflexivity. Qed.
Theorem successor:derives [](Sentences.sentence claim).
Proof.
 assert(s:seq C[](forall_name true 0 1(no(forall_name true 2 3(no(matches 2 3)))))).
 { intro_all;intro_all;assume;apply(have C _ actual);[inherited select|].
   assume;openw 2(ex 3(meet(named true 2 3)(matches 2 3)));[hyp|].
   openw 3(meet(named true 2 3)(matches 2 3));[hyp|].
   apply(useA _ _(matches 2 3));[apply(useA _ _(named true 2 3));[apply(take _ _ 3),(take _ _ 2);hyp|apply(left _ _ _(matches 2 3));hyp]|apply(right _ _(named true 2 3));hyp]. }
 exact(s 0 Uniform.Language.empty).
Qed.
Theorem mixed:derives [](Sentences.mixed claim).
Proof. apply(Sentences.from_lines lines);[exact(proj1(checked _ (or_intror eq_refl)))|exact successor]. Qed.
Theorem joint:derives [](conjunction(Sentences.mixed claim)
 (conjunction(Sentences.mixed Quantified.claim)(conjunction(Sentences.mixed RankMeet.Source.claim)
 (conjunction(Sentences.mixed SeparationTest.Source.claim)
 (conjunction(Sentences.mixed(RankExt.Sentences.claim false))(Sentences.mixed(RankExt.Sentences.claim true))))))).
Proof. exact(conjunction_intro _ _ _ _ mixed Quantified.joint). Qed.
Print Assumptions checked.
Print Assumptions select.
Print Assumptions successor.
Print Assumptions joint.
