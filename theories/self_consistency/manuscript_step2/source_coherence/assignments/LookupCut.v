(** Top substitution at a physical lookup. The replacement, the declaration
    and the positive index are arbitrary. The substitution may have been
    computed in a different original model from the lookup. *)
From Stdlib Require Import List.
From ManuscriptLookupCoherence Require Predecessors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftCancellation ArithmeticSelectedVariableClassifier
 ArithmeticLookupFunctionality ArithmeticCallArguments ArithmeticCheckerFacts ArithmeticEquality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality.
Local Abbreviation ext := (binary GExtend).
Local Abbreviation row W R op args := (fact R (Succ W) op args).

Theorem weakening G Q O D A i t h
 (raw : derives G (model Q O (Succ Q)))
 (lower : derives G (row Q O Lookup [D;i;t]))
 (upper : derives G (row Q O Lookup [ext D A;Succ i;h])) :
 derives G (row Q O Shift [Zero;t;h]).
Proof.
 eapply Predecessors.previous; [exact raw|exact upper|].
 intros J f v move old edge. rewrite fact_rename.
 pose proof (move _ lower) as base. rewrite fact_rename in base.
 pose proof (move _ raw) as mdl. rewrite model_rename in mdl.
 pose (same := ArithmeticLookupFunctionality.lookup_unique _ _ _ _ _ _ _ mdl old base).
 eapply ArithmeticCallArguments.three_equal; [apply eq_reflexivity|exact same|apply eq_reflexivity|exact edge].
Qed.

Theorem newest G Q O W R D A h u l
 (raw : derives G (model Q O (Succ Q))) (work : derives G (model W R (Succ W)))
 (lookup : derives G (row Q O Lookup [ext D A;Zero;h]))
 (cut : derives G (row W R Substitute [Zero;u;h;l])) :
 derives G (Eq l A).
Proof.
 exact (ArithmeticShiftCancellation.cross_model _ _ _ _ _ _ _ _ _ _ raw work
   (ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ raw lookup) cut).
Qed.

Theorem older G Q O W R D A i h u l t
 (raw : derives G (model Q O (Succ Q))) (work : derives G (model W R (Succ W)))
 (upper : derives G (row Q O Lookup [ext D A;Succ i;h]))
 (lower : derives G (row Q O Lookup [D;i;t]))
 (cut : derives G (row W R Substitute [Zero;u;h;l])) :
 derives G (Eq l t).
Proof.
 exact (ArithmeticShiftCancellation.cross_model _ _ _ _ _ _ _ _ _ _ raw work
   (weakening _ _ _ _ _ _ _ _ raw lower upper) cut).
Qed.
Print Assumptions weakening.
Print Assumptions newest.
Print Assumptions older.
