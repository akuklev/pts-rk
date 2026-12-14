(** The unbounded assignment operation as one closed sentence of functional R. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From ModelChoice Require Virtual Moves.
From Algebraic Require Selection.
From ClosedCut Require Stopped Stabilizer Carrier Pair Assignments.
Import ListNotations FirstOrder FunctionalSyntax.
Definition admitted {n} (x:term n) := Carrier.member Selection.law x.
Definition equations {n} (x s:term n) :=
 universal(conjunction
   (iff(Pair.projection true (Pair.cons(trename fsucc x)(trename fsucc s))(variable fzero))
        (equal(variable fzero)(trename fsucc x)))
   (iff(Pair.projection false (Pair.cons(trename fsucc x)(trename fsucc s))(variable fzero))
        (equal(variable fzero)(trename fsucc s)))).
Definition extension {n} (x s:term n) := conjunction(admitted(Pair.cons x s))
 (conjunction(neg(equal(Pair.cons x s)zero))(equations x s)).
Theorem at_inputs {n} G (x s:term n) (cl:derives G(Virtual.closed Stopped.law))
 (X:derives G(admitted x))(S0:derives G(admitted s)) : derives G(extension x s).
Proof.
 apply conjunction_intro;[exact(Pair.extend _ G _ _ cl X S0)|].
 apply conjunction_intro;[exact(Pair.nonzero _ G _ _ X S0)|].
 apply universal_intro.
 assert(inc:Moves.include G (map(frename fsucc)G)fsucc)by(intros F h;now apply in_map).
 pose proof(Stabilizer.closed_move _ _ _ _ _ inc cl)as CL.
 pose proof(Stabilizer.move _ _ _ _ _ _ inc X)as A.
 pose proof(Stabilizer.move _ _ _ _ _ _ inc S0)as B.
 apply conjunction_intro;[exact(Pair.read _ true _ _ _ _ CL A B)|exact(Pair.read _ false _ _ _ _ CL A B)].
Qed.
Definition coding {n} : formula n :=
 let x:=@variable (S(S n))(fsucc fzero) in let s:=@variable (S(S n)) fzero in
 conjunction(admitted zero)
 (universal(universal(implication(conjunction(admitted x)(admitted s))(extension x s)))).
Theorem closed_coding : @derives 0 [] (implication(Virtual.closed Stopped.law)coding).
Proof.
 apply implication_intro,conjunction_intro.
 - apply Carrier.zero_member,ModelChoice.Choice.standard.
 - apply universal_intro,universal_intro,implication_intro,at_inputs.
   + apply under. cbn [map]. rewrite !Virtual.closed_ren. apply here_rule.
   + exact(conjunction_left _ _ _ _ (here_rule _ _)).
   + exact(conjunction_right _ _ _ _ (here_rule _ _)).
Qed.
Print Assumptions closed_coding.
