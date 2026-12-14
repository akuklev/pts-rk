(** Lift an actual declaration substitution underneath an additional binder.
    Both shifted classifier endpoints are recovered from their lookup rows. *)
From Stdlib Require Import List.
From ManuscriptSourceAssignments Require LookupCut.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionLower ArithmeticScopeCarrier
 ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier ArithmeticSelectedVariableClassifier
 ArithmeticOrderDeductions ArithmeticCheckerFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext := (binary GExtend).
Local Abbreviation row W R op args := (fact R (Succ W) op args).

Section Lift.
Variables (G : list formula) (B R V U Z S W T n k u v A C : term).
Context (source : derives G (model B R (Succ B))) (scopes : derives G (model V U (Succ V)))
 (shifts : derives G (model Z S (Succ Z))) (dest : derives G (model W T (Succ W)))
 (sv : derives G (Le (ArithmeticScopeCarrier.scope_limit B) V))
 (vz : derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
 (zw : derives G (Le (ArithmeticSubstitutionTransportCarrier.limit Z) W))
 (kn : derives G (Le k n)) (dom : derives G (row B R Scope [Succ n;A]))
 (operand : derives G (row V U Scope [n;u])) (lifted : derives G (row Z S Shift [Zero;u;v]))
 (domain_cut : derives G (row B R Substitute [k;u;A;C])).

Lemma through_shifts h x (left : derives G (row Z S Shift [Zero;A;h]))
 (right : derives G (row Z S Shift [Zero;C;x])) :
 derives G (row W T Substitute [Succ k;v;h;x]).
Proof.
 exact (ArithmeticSubstitutionLower.substitute_transport G B R V U Z S W T n k Zero u v A C x h
   source scopes shifts dest sv vz zw (zero G k) kn dom operand lifted domain_cut right left).
Qed.

Theorem newest D E h x (left : derives G (row Z S Lookup [ext D A;Zero;h]))
 (right : derives G (row Z S Lookup [ext E C;Zero;x])) :
 derives G (row W T Substitute [Succ k;v;h;x]).
Proof.
 exact (through_shifts h x
   (ArithmeticSelectedVariableClassifier.zero_shift G Z S D A h shifts left)
   (ArithmeticSelectedVariableClassifier.zero_shift G Z S E C x shifts right)).
Qed.

Theorem older D E F H i j h x
 (old_left : derives G (row Z S Lookup [D;i;A])) (old_right : derives G (row Z S Lookup [E;j;C]))
 (left : derives G (row Z S Lookup [ext D F;Succ i;h]))
 (right : derives G (row Z S Lookup [ext E H;Succ j;x])) :
 derives G (row W T Substitute [Succ k;v;h;x]).
Proof.
 exact (through_shifts h x
   (LookupCut.weakening G Z S D F i A h shifts old_left left)
   (LookupCut.weakening G Z S E H j C x shifts old_right right)).
Qed.
End Lift.
Print Assumptions newest.
Print Assumptions older.
