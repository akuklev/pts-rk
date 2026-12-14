(** The four local original clauses used by the binder construction. Each
    Rule row is emitted by the same bounded graft as source-rule 15. *)
From SubstitutionBinders Require Import Ops.
From SignedPacket Require Graft Conversion.
From RetainedCut Require Seed.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation atR R Q := (fact R (Succ Q)).
Local Abbreviation dom := (binary GExtend).
Local Abbreviation U := (unary TSort).
Local Opaque Seed.pad.
Section Rules.
Variables (G:list formula) (Q R S:term).
Hypotheses (small:derives G(model Q R (Succ Q))) (mid:derives G(model (Seed.pad Q) S (Succ (Seed.pad Q)))).
Local Ltac field := first [apply zero | multimatch goal with
  | H : derives _ (fact _ _ _ _) |- _ => first [exact (Graft.field _ _ _ _ _ 0 H)|exact (Graft.field _ _ _ _ _ 1 H)|exact (Graft.field _ _ _ _ _ 2 H)] end].

Lemma extension d D n ds A a av
  (g0:derives G (atR R Q Natural [d;n]))
  (g1:derives G (atR R Q Context [n;D]))
  (g2:derives G (atR R Q Scope [n;A]))
  (g3:derives G (atR R Q Natural [a;av]))
  (g4:derives G (atR R Q Natural [ds;Succ n]))
  : derives G (atR S (Seed.pad Q) Rule [pair_term (nc 1) (codes [d;D;A;a]);cj ds (dom D A);codes [tj d D A (U a)]]).
Proof.
  eapply (Graft.rule_row G Q R S ArithmeticCheckerRules.rule_extend 66
    (SubstRules.assign [d;D;n;ds;A;a;av]));
    [apply nth_error_In with 1;reflexivity|reflexivity|reflexivity|exact small|exact mid| | |].
  - intros ix;do 7 (destruct ix as [|ix];[unfold SubstRules.assign;cbn [nth];field|]);destruct ix;apply zero.
  - apply eq_reflexivity.
  - change (derives G (values (predicate R (Succ Q)) [invoke Natural [d;n];invoke Context [n;D];invoke Scope [n;A];invoke Natural [a;av];invoke Natural [ds;Succ n]])).
    cbn [values formulas map];rewrite !predicate_inst;repeat first [assumption|apply and_intro|apply eq_reflexivity].
Qed.

Lemma variable d D n i iv Y
  (g0:derives G (atR R Q Natural [d;n]))
  (g1:derives G (atR R Q Context [n;D]))
  (g2:derives G (atR R Q Natural [i;iv]))
  (g3:derives G (atR R Q Lookup [D;iv;Y]))
  (test:derives G (Le (Succ iv) n))
  : derives G (atR S (Seed.pad Q) Rule [pair_term (nc 3) (codes [d;D;i]);tj d D (unary TVar i) Y;codes [cj d D]]).
Proof.
  eapply (Graft.rule_row G Q R S ArithmeticCheckerRules.rule_variable 68
    (SubstRules.assign [d;D;n;Zero;i;iv;Y]));
    [apply nth_error_In with 3;reflexivity|reflexivity|reflexivity|exact small|exact mid| | |].
  - intros ix;do 7 (destruct ix as [|ix];[unfold SubstRules.assign;cbn [nth];field|]);destruct ix;apply zero.
  - apply and_intro;[exact test|apply eq_reflexivity].
  - change (derives G (values (predicate R (Succ Q)) [invoke Natural [d;n];invoke Context [n;D];invoke Natural [i;iv];invoke Lookup [D;iv;Y]])).
    cbn [values formulas map];rewrite !predicate_inst;repeat first [assumption|apply and_intro|apply eq_reflexivity].
Qed.

Lemma reverse d D n X Y A
  (g0:derives G (atR R Q Natural [d;n]))
  (g1:derives G (atR R Q Context [n;D]))
  (g2:derives G (atR R Q Scope [n;X]))
  (g3:derives G (atR R Q Scope [n;Y]))
  (g4:derives G (atR R Q Scope [n;A]))
  : derives G (atR S (Seed.pad Q) Rule [pair_term (nc 9) (codes [d;D;X;Y;A]);ej d D Y X A;codes [ej d D X Y A]]).
Proof.
  eapply (Graft.rule_row G Q R S ArithmeticCheckerRules.rule_symmetry 74
    (SubstRules.assign [d;D;n;Zero;X;Y;A]));
    [apply nth_error_In with 9;reflexivity|reflexivity|reflexivity|exact small|exact mid| | |].
  - intros ix;do 7 (destruct ix as [|ix];[unfold SubstRules.assign;cbn [nth];field|]);destruct ix;apply zero.
  - apply eq_reflexivity.
  - change (derives G (values (predicate R (Succ Q)) [invoke Natural [d;n];invoke Context [n;D];invoke Scope [n;X];invoke Scope [n;Y];invoke Scope [n;A]])).
    cbn [values formulas map];rewrite !predicate_inst;repeat first [assumption|apply and_intro|apply eq_reflexivity].
Qed.
End Rules.
Print Assumptions extension.
Print Assumptions variable.
Print Assumptions reverse.
