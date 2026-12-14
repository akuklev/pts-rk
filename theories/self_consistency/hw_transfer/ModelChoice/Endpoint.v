(** Eliminate the stopped sentence and the entire model tuple together.
    The caller supplies one physical ground certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Virtual Choice Selected Readback Moves.
Import ListNotations FirstOrder FunctionalSyntax.

Lemma seed_ren {n m} (r:Fin n->Fin m) P v : frename r (fm(names v)P)=fm(names v)P.
Proof. apply Cut.template_ren;intro i;apply rename_numeral. Qed.

Theorem from_stopped {n} G P i ys (Z:formula n)
 (st:derives G(Virtual.stopped(Choice.law P(S(length ys)))))
 (seed:derives G(fm(names(Selected.ground_env(i::ys)))P))
 (use:forall m J (r:Fin n->Fin m),Moves.include G J r -> forall b xs,
   derives J(Virtual.stop(Choice.law P(S(length ys)))b) ->
   Readback.report J P (length ys)b xs -> derives J(frename r Z)) : derives G Z.
Proof.
 pose(L:=Choice.law P(S(length ys))).
 eapply existential_elim;[exact st|].
 pose(b:=@variable (S n) fzero).
 pose(K:=Virtual.stop L b::map(frename fsucc)G).
 change(derives K(frename fsucc Z)).
 assert(inc:Moves.include G K fsucc) by (intros A ha;right;now apply in_map).
 pose(stop:=here_rule (map(frename fsucc)G)(Virtual.stop L b)).
 pose proof(Moves.proof _ _ seed _ _ _ inc)as ground;rewrite seed_ren in ground.
 apply(Readback.from_numerals K P b i ys (frename fsucc Z) stop ground).
 intros m J r moved xs report. pose(f:=fun j=>r(fsucc j)).
 rewrite(Moves.form_comp Z _ _ fsucc r f) by reflexivity.
 assert(all:Moves.include G J f).
 { intros A ha;rewrite <-(Moves.form_comp A _ _ fsucc r f) by reflexivity.
   apply moved,inc,ha. }
 apply(use m J f all (trename r b)xs);[|exact report].
 rewrite <-Virtual.stop_ren;apply(Moves.proof K _ stop m r J moved).
Qed.
Print Assumptions from_stopped.
