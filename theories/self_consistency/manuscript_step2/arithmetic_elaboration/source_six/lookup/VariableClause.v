(** Comparison at two original tag-3 sites. Both numeric indices and both
    classifier codes are read from the original clause assignments. *)
From Stdlib Require Import List.
From ManuscriptLookupCoherence Require ContextLookup.
From ManuscriptUntaggedEquality Require Sites Family.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornProofs
 ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticCheckerFacts ArithmeticCallSyntax
 ArithmeticCallArguments ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation lk W R D i x := (fact R (Succ W) Lookup [D;i;x]).
Local Abbreviation num W R a i := (fact R (Succ W) Natural [a;i]).
Definition original W R a :=
 ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R (Succ W))
   (map (subst_term a) (ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_variable)).

Lemma fields G W R a (h:derives G (original W R a)) :
 derives G (And (num W R (a 4) (a 5)) (lk W R (a 1) (a 5) (a 6))).
Proof.
 unfold original in h.
 change (derives G (ArithmeticClauseInvariant.formulas
   [inst (subst_term a (invoke Natural [Var 0;Var 2])) (ArithmeticHornInstanceSyntax.predicate R (Succ W));
    inst (subst_term a (invoke Context [Var 2;Var 1])) (ArithmeticHornInstanceSyntax.predicate R (Succ W));
    inst (subst_term a (invoke Natural [Var 4;Var 5])) (ArithmeticHornInstanceSyntax.predicate R (Succ W));
    inst (subst_term a (invoke Lookup [Var 1;Var 5;Var 6])) (ArithmeticHornInstanceSyntax.predicate R (Succ W))])) in h.
 rewrite !ArithmeticCallSyntax.invoke_subst,!ArithmeticHornInstanceSyntax.predicate_inst in h.
 pose (rest:=and_right _ _ _ (and_right _ _ _ h)).
 exact (and_intro _ _ _ (and_left _ _ _ rest) (and_left _ _ _ (and_right _ _ _ rest))).
Qed.

Theorem compare G e W R V H z n a b
 (raw:derives G (model W R (Succ W)))
 (contexts:derives G (ContextLookup.corresponding e W R V H z n (a 1) (b 1)))
 (subject:derives G (Eq (unary TVar (a 4)) (unary TVar (b 4))))
 (left:derives G (original W R a)) (right:derives G (original W R b)):
 derives G (Family.family e V H z n (a 6) (b 6)).
Proof.
 pose (l:=fields _ _ _ _ left);pose (r:=fields _ _ _ _ right).
 eapply (ContextLookup.decoded _ _ _ _ _ _ _ _ _ _ (a 4) (a 5) (b 5));
 [exact raw|exact contexts|exact (and_left _ _ _ l)| |exact (and_right _ _ _ l)|exact (and_right _ _ _ r)].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ r)].
 split;[apply symmetry;exact (ArithmeticTreeDeductions.unary_injective _ _ _ _ subject)|split;[apply eq_reflexivity|exact tt]].
Qed.

Theorem at_equal_contexts G e W R V H n a b
 (raw:derives G (model W R (Succ W))) (tables:derives G (Sites.tables e))
 (six:derives G (TypingProgram.model V (e 3) (Succ(e 2)) H))
 (space:derives G (Le (Workspace.price(e 4)) V)) (contexts:derives G (Eq (a 1) (b 1)))
 (subject:derives G (Eq (unary TVar (a 4)) (unary TVar (b 4))))
 (left:derives G (original W R a)) (right:derives G (original W R b)):
 derives G (Family.family e V H (Workspace.price(e 4)) n (a 6) (b 6)).
Proof.
 eapply compare;[exact raw|eapply ContextLookup.equal_contexts;eassumption|exact subject|exact left|exact right].
Qed.
Print Assumptions compare.
Print Assumptions at_equal_contexts.
