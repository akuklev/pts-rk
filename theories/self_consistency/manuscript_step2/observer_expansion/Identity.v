(** Exact boundary at the identity redex. The output token must be formed
    for the collected domain. The operand and its proof are arbitrary. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export Redex Membership.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionVariableValues ArithmeticFactTransport ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
From PTSrk.FiniteObservations Require Import ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation row V H:=(fact H(Succ V)).
Local Abbreviation var:=(unary TVar).
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation cv:=(atom CVar).
Local Abbreviation nilc:=(atom GEmpty).
Local Abbreviation one q:=(pair_term q nilc).
Definition price B:=iterate 500(iterate 500 B).
Theorem necessary G W R V H a E A j u q (raw:derives G(model W R(Succ W)))
 (md:derives G(ObservationProgram.model V R(Succ W)H))(idx:derives G(row W R Natural[j;Zero]))
 (rebuilt:derives G(expanded V H a E A(var j)u q)):derives G(row V H Scope[q]).
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact rebuilt].
 unfold ArithmeticQuantifierBlocks.raise;rewrite fact_rename;cbn[map].
 match goal with |-derives (?P::?C) _=>pose(mv:=under_block 3 G V P);pose(h:=here C P) end.
 pose proof(mv _ md) as m1;rewrite ArgumentSelection.model_rename in m1.
 pose proof(mv _ raw) as r;rewrite model_rename in r.
 pose proof(mv _ idx) as i;rewrite fact_rename in i;cbn[map rename_term] in i.
 eapply formed_member;[exact m1|exact(and_left _ _ _ h)|].
 eapply ObservationCases.newest;[exact m1|].
 eapply VariableCut.read_variable;[exact r|exact m1|exact i|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h)))].
Qed.
Theorem sufficient G W R V H T K B a E A j u y q d
 (raw:derives G(model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (md:derives G(ObservationProgram.model T R(Succ W)K))(space:derives G(Le(price B)T))
 (cap:derives G(Le V B))(af:derives G(Le A B))(jf:derives G(Le j B))
 (idx:derives G(row W R Natural[j;Zero]))(cut:derives G(row W R Substitute[Zero;u;var j;y]))
 (typed:derives G(row T K Scope[q]))(checked:derives G(observes V H a E y q d)):
 derives G(expanded T K a E A(var j)u q).
Proof.
 assert(o:derives G(observes V H a E u q d)).
 { eapply (ArithmeticFactTransport.transport _ _ _ _ [a;E;y;q;d]);[|exact checked].
   repeat split;first[apply eq_reflexivity|exact(ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ raw idx cut)|exact tt]. }
 pose(large:=transitive _ _ _ _ cap (transitive _ _ _ _ (increasing 500 G B)(transitive _ _ _ _ (increasing 500 G (iterate 500 B)) space))).
 pose(arg:=Rows.copy _ _ _ _ _ _ _ _ _ large old md o).
 pose(vals:=[a;E;A;j;u;q;d]).
 assert(f:fits G B vals).
 { cbn[vals fits];repeat split;first[exact af|exact jf|eapply transitive;[first[exact(within _ _ _ _ _ 0 o)|exact(within _ _ _ _ _ 1 o)|
 exact(within _ _ _ _ _ 2 o)|exact(within _ _ _ _ _ 3 o)|exact(within _ _ _ _ _ 4 o)]|exact cap]|exact tt]. }
 Ltac bounds G B vals f := cbn[fits];repeat split;first[exact tt|apply zero|
    Rows.charge G B vals f (atom GEmpty)|Rows.charge G B vals f (atom CVar)|
    Rows.charge G B vals f (one(Var 5))|Rows.charge G B vals f (one(Var 6))|
    Rows.charge G B vals f (var(Var 3))|Rows.charge G B vals f (cell(Var 1)(one(Var 5)))|
    Rows.charge G B vals f (binary TLam(Var 2)(var(Var 3)))|Rows.charge G B vals f (unary CAbstraction(atom CVar))|
    let rec pick n:=first[Rows.charge G B vals f (Var n)|lazymatch n with 6=>fail 1|_=>pick(S n) end] in pick O].
 pose(empty:=Rows.nil_domain _ _ _ _ _ (iterate 500 B) md space tt).
 eapply(Redex.graft _ _ _ _ _ (iterate 500 B) _ _ _ _ _ _ (one q) cv (one d) md space);[bounds G B vals f| | |].
 - apply(Rows.cons_domain _ _ _ _ _ (iterate 500 B) md space);[bounds G B vals f|exact typed|exact empty].
 - apply(Rows.cons_args _ _ _ _ _ (iterate 500 B) md space);[bounds G B vals f|exact arg|].
   apply(Rows.nil_args _ _ _ _ _ (iterate 500 B) md space);bounds G B vals f.
 - apply(Rows.variable _ _ _ _ _ (iterate 500 B) md space _ _ _ _ Zero);[bounds G B vals f| |exact idx].
   apply(Rows.lookup_at_zero _ _ _ _ _ (iterate 500 B) md space);[bounds G B vals f|].
   apply(Rows.head_member _ _ _ _ _ (iterate 500 B) md space);bounds G B vals f.
Qed.
Print Assumptions necessary.
Print Assumptions sufficient.
