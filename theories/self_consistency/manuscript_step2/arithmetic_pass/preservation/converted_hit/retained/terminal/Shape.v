(** Endpoint keys coincide with the root at zero steps. An abstraction
    at the root forces strict descent for every witness in the packet. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticDiscreteOrder
 ArithmeticTreeDeductions ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRetainedDomain Require Domain.
From ManuscriptRetainedTerminal Require Packet.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma strict G V H c v top (row:derives G(Packet.witness V H c v))
 (head:derives G(Eq c(unary CAbstraction top))):derives G(Le(Succ(v 0))c).
Proof.
 pose(other:=and_right _ _ _ row).
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete _ _ _ (and_left _ _ _(and_right _ _ _ other)))| |apply here].
 apply false_elim.
 pose(eq:=ArithmeticEquality.transitivity _ _ _ _ (here G(Eq(v 0)c))(under _ _ _ head)).
 eapply or_elim;[apply under;exact(and_left _ _ _ other)| |].
 all:eapply ArithmeticTreeDeductions.unary_distinct;[|eapply ArithmeticEquality.transitivity;[eapply ArithmeticEquality.symmetry;apply here|apply under;exact eq]];discriminate.
Qed.
Lemma outside G M V H c v (row:derives G(Packet.witness V H c v)):derives G(Not(Domain.good M(v 0))).
Proof.
 apply imp_intro;pose(tag:=and_left _ _ _(and_right _ _ _ row)).
 eapply or_elim;[apply under;exact tag| |].
 - eapply Domain.no_app;eapply Domain.transport;[apply here|apply under,here].
 - eapply Domain.no_conv;eapply Domain.transport;[apply here|apply under,here].
Qed.
Print Assumptions strict.
Print Assumptions outside.
