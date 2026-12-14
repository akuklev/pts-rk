From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Hw Require Import Theories Hilbert EAInterpretation HFiniteMarginSemantics.
From EqualityPatterns Require Import Patterns Equivalence.
From CutTransfer Require Transfer.
Theorem both n p m (sc:scope n p) :
 let phi:=hfm_prefix n (code p) in
 let inhabit:=exists b (t:Term nat 0), @typ nat RankSorts 0 ε t (Transfer.classifier phi m b) in
 (Provable TEA(ea_superexp_translation phi) <-> inhabit) /\
 (Provable TEA(ea_double_superexp_translation phi) <-> inhabit).
Proof.
 intros phi inhabit;assert(bridge:stages n p m <-> inhabit).
 { split;[intros [b [[t wt]]];exists b,t;exact wt|intros [b [t wt]];exists b;constructor;now exists t]. }
 split;unfold phi;rewrite <-bridge;[apply single|apply double];assumption.
Qed.
Print Assumptions both.
From EqualityPatterns Require Stages.
Theorem any_stage_gives_tail phi m b t
 (old:@typ nat RankSorts 0 ε t (Transfer.classifier phi m b)) :
 forall j, b<=j -> {u | @typ nat RankSorts 0 ε u (Transfer.classifier phi m j)}.
Proof. intros j enough;exact(@Stages.promote _ b j enough (exist _ t old)). Defined.
Print Assumptions any_stage_gives_tail.
From Hw Require Import Syntax.
From EqualityPatterns Require LanguageBoundary.
Theorem two_elements (em:forall P:Prop, ~~P->P) :
 let phi:=Not(All(All(Eq(Var 0)(Var 1)))) in
 Provable TEA(ea_superexp_translation phi) /\ Provable TEA(ea_double_superexp_translation phi) /\
 forall m b (t:Term nat 0), ~ @typ nat RankSorts 0 ε t (Transfer.classifier phi m b).
Proof.
 intros phi;split;[exact(LanguageBoundary.ea_two em false)|split;[exact(LanguageBoundary.ea_two em true)|]].
 intros m b t wt;apply(LanguageBoundary.empty_at_every_stage m b);constructor;now exists t.
Qed.
Print Assumptions two_elements.
