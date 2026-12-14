(** Equality conversion (original tag 15). The two endpoint conversions are
    literal tag-7 trees, with the same signed classifier child in both. *)
From SubstitutionBinders Require Import Ops.
From SignedPacket Require Graft Packet.
From RetainedCut Require Seed Cut.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticCallSyntax
  ArithmeticFiniteSetActions ArithmeticPolynomialTermEnvelope ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticClauseInvariant.ArithmeticClauseInvariant
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax.
Local Abbreviation rawat R Q := (fact R (Succ Q)).
Local Abbreviation U := (unary TSort).
Local Abbreviation rn := rename_term.
Local Opaque Seed.pad.
Definition price Q := Seed.pad (Seed.pad Q).

Definition key (e : bool) d D t u A B g :=
  if e then pair_term (nc 15) (codes [d;D;t;u;A;B;g])
       else pair_term (nc 7) (codes [d;D;t;A;B;g]).
Definition label (e : bool) d D t u A := if e then ej d D t u A else tj d D t A.

Definition guards R Q d D n t u A B g gv :=
  formulas [rawat R Q Natural [d;n]; rawat R Q Context [n;D];
            rawat R Q Scope [n;t]; rawat R Q Scope [n;u];
            rawat R Q Scope [n;A]; rawat R Q Scope [n;B]; rawat R Q Natural [g;gv]].

Lemma clause_row (e : bool) G Q R T d D n t u A B g gv
  (small : derives G (model Q R (Succ Q)))
  (mid : derives G (model (Seed.pad Q) T (Succ (Seed.pad Q))))
  (site : derives G (guards R Q d D n t u A B g gv)) :
  derives G (rawat T (Seed.pad Q) Rule
    [key e d D t u A B g; label e d D t u B;
     codes [label e d D t u A;ej d D A B (U g)]]).
Proof.
  assert (depth_row : derives G (rawat R Q Natural [d;n])) by (slot 0 site).
  assert (ctx : derives G (rawat R Q Context [n;D])) by (slot 1 site).
  assert (st : derives G (rawat R Q Scope [n;t])) by (slot 2 site).
  assert (su : derives G (rawat R Q Scope [n;u])) by (slot 3 site).
  assert (sa : derives G (rawat R Q Scope [n;A])) by (slot 4 site).
  assert (sb : derives G (rawat R Q Scope [n;B])) by (slot 5 site).
  assert (ng : derives G (rawat R Q Natural [g;gv])) by (slot 6 site).
  Ltac bound_field :=
    first [apply zero | multimatch goal with
      | H : derives _ (rawat _ _ _ _) |- _ =>
         first [exact (Graft.field _ _ _ _ _ 0 H)|exact (Graft.field _ _ _ _ _ 1 H)]
      end].
  destruct e.
  - eapply (Graft.rule_row G Q R T ArithmeticCheckerRules.rule_equality_conversion 80
      (SubstRules.assign [d;D;n;Zero;t;u;A;B;g;gv]));
      [apply nth_error_In with 15; reflexivity|reflexivity|reflexivity|exact small|exact mid| |apply eq_reflexivity|].
    + intros [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]; unfold SubstRules.assign; cbn [nth]; try bound_field.
      destruct i; apply zero.
    + change (derives G (values (predicate R (Succ Q)) [invoke Natural [d;n];invoke Context [n;D];
        invoke Scope [n;t];invoke Scope [n;u];invoke Scope [n;A];invoke Scope [n;B];invoke Natural [g;gv]])).
      cbn [values formulas map]; rewrite !predicate_inst. repeat first [assumption|apply and_intro|apply eq_reflexivity].
  - eapply (Graft.rule_row G Q R T ArithmeticCheckerRules.rule_conversion 72
      (SubstRules.assign [d;D;n;Zero;t;A;B;g;gv]));
      [apply nth_error_In with 7; reflexivity|reflexivity|reflexivity|exact small|exact mid| |apply eq_reflexivity|].
    + intros [|[|[|[|[|[|[|[|[|i]]]]]]]]]; unfold SubstRules.assign; cbn [nth]; try bound_field.
      destruct i; apply zero.
    + change (derives G (values (predicate R (Succ Q)) [invoke Natural [d;n];invoke Context [n;D];
        invoke Scope [n;t];invoke Scope [n;A];invoke Scope [n;B];invoke Natural [g;gv]])).
      cbn [values formulas map]; rewrite !predicate_inst. repeat first [assumption|apply and_intro|apply eq_reflexivity].
Qed.

(** Certificate fields are the equality, left typing, right typing, and
    classifier formation, in that order. *)
Definition claims d D t u A g (p : nat -> term) :=
  [(p 0,ej d D t u A); (p 1,tj d D t A); (p 2,tj d D u A); (p 3,tj d D A (U g))].
Definition result_codes d D t u A B g (p q : nat -> term) i :=
  match i with
  | 0 => Graft.node (ej d D t u B) (key true d D t u A B g) (p 0) (q 0)
  | 1 => Graft.node (tj d D t B) (key false d D t u A B g) (p 1) (q 0)
  | 2 => Graft.node (tj d D u B) (key false d D u t A B g) (p 2) (q 0)
  | _ => q 2
  end.

Lemma swap_guards G R Q d D n t u A B g gv (site : derives G (guards R Q d D n t u A B g gv)) :
  derives G (guards R Q d D n u t A B g gv).
Proof.
  unfold guards; cbn [formulas].
  do 7 (apply and_intro; [first [slot 0 site|slot 1 site|slot 2 site|slot 3 site|slot 4 site|slot 5 site|slot 6 site]|]).
  apply eq_reflexivity.
Qed.

Theorem assemble G Q R T S d D n t u A B a g h gv p q
  (small : derives G (model Q R (Succ Q)))
  (mid : derives G (model (Seed.pad Q) T (Succ (Seed.pad Q))))
  (large : derives G (model (price Q) S (Succ (price Q))))
  (site : derives G (guards R Q d D n t u A B g gv))
  (terms : derives G (Packet.rows R Q (claims d D t u A a p)))
  (types : derives G (Packet.rows R Q (claims d D A B (U g) h q))) :
  derives G (Packet.rows S (price Q) (claims d D t u B g (result_codes d D t u A B g p q))).
Proof.
  pose (first := Packet.copy_rows _ _ _ _ _ _ (Graft.width G Q) small mid terms).
  pose (second := Packet.copy_rows _ _ _ _ _ _ (Graft.width G Q) small mid types).
  pose (graft := Graft.binary_node G (Seed.pad Q) T S).
  pose (original := clause_row true _ _ _ _ _ _ _ _ _ _ _ _ _ small mid site).
  pose (left := clause_row false _ _ _ _ _ _ _ _ _ _ _ _ _ small mid site).
  pose (right := clause_row false _ _ _ _ _ _ _ _ _ _ _ _ _ small mid (swap_guards _ _ _ _ _ _ _ _ _ _ _ _ site)).
  unfold claims; cbn [Packet.rows]; apply and_intro; [|apply and_intro; [|apply and_intro; [|apply and_intro]]].
  - eapply graft; [exact mid|exact large|exact original|slot 0 first|slot 0 second].
  - eapply graft; [exact mid|exact large|exact left|slot 1 first|slot 0 second].
  - eapply graft; [exact mid|exact large|exact right|slot 2 first|slot 0 second].
  - eapply ArithmeticModelCarrier.original_fact; [apply Graft.width|exact mid|exact large|slot 2 second].
  - apply eq_reflexivity.
Qed.
Print Assumptions assemble.
