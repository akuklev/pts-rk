(** A literal binary node in the original checker. The price is charged to
    the incoming rule row and the two accepted child codes. *)
From SubstitutionBinders Require Import Ops.
From CutTransform Require Import Expansion.
From RetainedCut Require Seed.
From LocalLookup Require RuleWidth.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticPolynomialTermEnvelope
  ArithmeticBoundedWorkerLogarithm ArithmeticGroundClauseConstruction ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rawat R Q := (fact R (Succ Q)).
Local Opaque Seed.pad.

Definition width G Q : derives G (Le Q (Seed.pad Q)) := Seed.start G Q (Succ Zero).

Lemma field G Q R op xs i (row : derives G (rawat R Q op xs)) :
  derives G (Le (nth i xs Zero) Q).
Proof. exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ i row)). Qed.

Definition node j r p q := Expansion.tree j r (codes [p;q]).

Theorem binary_node G Q R S r j p x q y
  (small : derives G (model Q R (Succ Q)))
  (large : derives G (model (Seed.pad Q) S (Succ (Seed.pad Q))))
  (rule : derives G (rawat R Q Rule [r;j;codes [x;y]]))
  (first : derives G (rawat R Q Tree [p;x]))
  (second : derives G (rawat R Q Tree [q;y])) :
  derives G (rawat S (Seed.pad Q) Tree [node j r p q;j]).
Proof.
  pose (up := ArithmeticModelCarrier.original_fact G Q (Seed.pad Q) R S).
  pose (copy := fun op xs => up op xs (width G Q) small large).
  pose (v := SubstRules.assign [r;j;p;x;q;y]).
  assert (caps : forall i, derives G (Le (v i) Q)).
  { intros [|[|[|[|[|[|i]]]]]]; unfold v, SubstRules.assign; cbn [nth].
    - exact (field _ _ _ _ _ 0 rule).
    - exact (field _ _ _ _ _ 1 rule).
    - exact (field _ _ _ _ _ 0 first).
    - exact (field _ _ _ _ _ 1 first).
    - exact (field _ _ _ _ _ 0 second).
    - exact (field _ _ _ _ _ 1 second).
    - destruct i; apply zero. }
  Ltac charge t v caps :=
    exact (Seed.charge _ _ t v _ eq_refl
      ltac:(rewrite PriceValue.replay_value; vm_compute; lia) caps).
  assert (nil_row : derives G (rawat S (Seed.pad Q) Children [codes [];codes []])).
  { apply Expansion.nil_row; [exact large|].
    charge (invoke Children [codes [];codes []]) v caps. }
  assert (tail_row : derives G (rawat S (Seed.pad Q) Children [codes [q];codes [y]])).
  { eapply Expansion.cons_row; [exact large|apply copy, second|exact nil_row|].
    charge (invoke Children [codes [Var 4];codes [Var 5]]) v caps. }
  assert (both : derives G (rawat S (Seed.pad Q) Children [codes [p;q];codes [x;y]])).
  { eapply Expansion.cons_row; [exact large|apply copy, first|exact tail_row|].
    charge (invoke Children [codes [Var 2;Var 4];codes [Var 3;Var 5]]) v caps. }
  eapply Expansion.node_row; [exact large|apply copy, rule|exact both|].
  charge (invoke Tree [node (Var 1) (Var 0) (Var 2) (Var 4);Var 1]) v caps.
Qed.

(** Emitting the raw Rule fact takes one pad of the original guard carrier.
    The same bound works for every literal rule in the original program. *)
Lemma rule_row G Q R S cl pos v k j js
  (legal : In cl ArithmeticCheckerRules.rules)
  (index : nth_error ArithmeticCheckerRules.program pos = Some cl)
  (head : subst_term (ArithmeticLocalAssignments.assign (ArithmeticClauseFormula.local_count cl) v)
            (ArithmeticHornProofs.head cl) = invoke Rule [k;j;codes js])
  (small : derives G (model Q R (Succ Q)))
  (large : derives G (model (Seed.pad Q) S (Succ (Seed.pad Q))))
  (caps : forall i, derives G (Le (v i) Q))
  (tests : derives G (subst_formula (ArithmeticLocalAssignments.assign (ArithmeticClauseFormula.local_count cl) v)
            (ArithmeticClauseInvariant.tests cl)))
  (rows : derives G (ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R (Succ Q))
            (map (subst_term (ArithmeticLocalAssignments.assign (ArithmeticClauseFormula.local_count cl) v))
            (ArithmeticHornProofs.premises cl)))) :
  derives G (rawat S (Seed.pad Q) Rule [k;j;codes js]).
Proof.
  eapply ArithmeticGroundClauseConstruction.original_instance; [exact index|exact large| | |exact tests| |].
  - intros i _. exact (transitive _ _ _ _ (caps i) (width G Q)).
  - rewrite head. apply eq_reflexivity.
  - exact (RuleReplay.promote _ _ _ _ _ _ (width G Q) small large rows).
  - rewrite <-head, RuleReplay.local_subst by apply ArithmeticBoundedClauseSyntax.head_bound.
    eapply (RuleWidth.price G cl (iterate 5 Q) Zero v legal (Seed.floor0 G Q)).
    intro i. exact (transitive _ _ _ _ (caps i) (Seed.start G Q Zero)).
Qed.
Print Assumptions binary_node.
Print Assumptions rule_row.
