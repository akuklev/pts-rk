(** Inclusive checker width below the first address that can name a key
    beyond the comparison cap. The judgment may be any original judgment. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticCallSyntax
 ArithmeticDiscreteOrder ArithmeticStructuralCallBounds ArithmeticSuccessorDeductions.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition fits W c:=Le(Succ W)(invoke Tree[Succ c;Zero]).
Lemma moved W c f:rename_formula f(fits W c)=fits(rename_term f W)(rename_term f c).
Proof. unfold fits;cbn [rename_formula rename_term];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma from_width G W cap (small:derives G(Le W cap)):derives G(fits W cap).
Proof. eapply transitive;[exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ small)|
 exact(ArithmeticCallBounds.call_field G Tree [Succ cap;Zero] 0)]. Qed.
Theorem key G W R cap p j (room:derives G(fits W cap))(actual:derives G(fact R(Succ W)Tree[p;j])):
 derives G(Le p cap).
Proof.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare G p cap)|apply here|apply false_elim].
 eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible _ W)|].
 eapply transitive;[apply under;exact room|].
 eapply transitive;[|apply under;exact(ArithmeticDiscreteOrder.reflects _ _ _(and_left _ _ _ actual))].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply here|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive].
Qed.
Print Assumptions key.
