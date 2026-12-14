(** The actual result token of the fresh-variable test is formed, including
    the four ignored arguments in its selector. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRelativeHornSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram.
From ManuscriptArithmeticTerminal Require Import ObserverRows SortObservation FreshTest.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation proof op xs:= (known(invoke op xs)).
Definition arrow xs q (D:proof Context [xs]) (Q:proof Scope [q]):proof Scope [pair_term xs q].
Proof.
 exact (priced (instance form_arrow 11 [xs;q] eq_refl eq_refl ltac:(repeat constructor) (D,(Q,tt)))
   (Add (invoke Scope [pair_term xs q]) (Add (sum [xs;q]) (Add (reserve D) (Add (reserve Q) Zero)))) eq_refl).
Defined.
Definition ignored_forms n : proof Scope [ignored n (atom NZero)].
Proof. induction n;[exact ground|exact (arrow _ _ nil_domain IHn)]. Defined.
Definition first_formed : proof Scope [first_token]:=
 arrow _ _ (cons_domain _ _ ground nil_domain) (ignored_forms 4).
Definition root : proof Scope [probe]:=arrow _ _ (cons_domain _ _ first_formed nil_domain) ground.
Definition price:=reserve root.
Theorem formed G V R m H (model:derives G(ObservationProgram.model V R m H))
 (zero:derives G(fact R m Natural [nc 0;Zero])) (room:derives G(Le price V)):
 derives G(fact H (Succ V) Scope [probe]).
Proof. exact (realize root model zero room). Qed.
Print Assumptions formed.
