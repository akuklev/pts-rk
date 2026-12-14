From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From Hw Require Import Theories Syntax Hilbert EAInterpretation ArithmeticSemantics
 HFiniteMarginSemantics HSetSemantics SuperexponentialCut TraceFormulas.
From CutTransfer Require Ground Transfer.
From Pi1Reflection Require StandardPart Predicate.
From Pi1Comparison Require Padding Removal Diagram Reflection Graphs Equation StreamTest.
From Pi1Models Require Arithmetic.
Import ListNotations.
Local Open Scope nat_scope.

(* One parameter, then the tower value, and on 2S the half in slot two. *)
Lemma one (classic:h_classical) q (bp:bounded q)(wf:formula_wf TPred q=true)(sc:scoped 1 q=true):
 (Provable TEA(ea_superexp_translation(All q)) <->
  Provable TEA(All(All(Imp(bounded_tower_formula(Var 0)(Var 1))(StandardPart.flat q)))))/\
 (Provable TEA(ea_double_superexp_translation(All q)) <->
  Provable TEA(All(All(All(Imp(And(half_graph_formula(Var 0)(Var 2))
          (bounded_tower_formula(Var 2)(Var 1)))(StandardPart.flat q)))))).
Proof. split;[exact(Padding.provability classic false 1 q bp wf sc)|
               exact(Padding.provability classic true 1 q bp wf sc)]. Qed.

Theorem closed_class (classic:h_classical) phi (ok:pi1_pred_sentenceb phi=true) two :
 exists k mat, bounded mat /\ closed(hfm_prefix k mat)=true /\
 (Provable TEA((if two:bool then ea_double_superexp_translation else ea_superexp_translation)phi)
  <-> Provable TEA(hfm_prefix k mat)).
Proof.
 destruct(hfm_accepted_decompose phi ok)as [n [q [pos [-> [bp [wf sc]]]]]].
 exists(Padding.slots two n),(Padding.matrix two n q);split;[apply Padding.matrix_bounded,bp|].
 split;[apply(Padding.legal two n q wf sc)|destruct two;[exact(Padding.provability classic true n q bp wf sc)|exact(Padding.provability classic false n q bp wf sc)]].
Qed.

Definition mixed i := match i with 0=>Graphs.addition|1=>Graphs.multiplication|
 2=>Graphs.exponential|_=>Graphs.interval end.
Definition inputs := Diagram.input.
Definition circuit := Diagram.arrow(inputs 0)(Diagram.arrow(inputs 1)
 (Diagram.arrow(inputs 2)(Diagram.arrow(inputs 3)(inputs 0)))).
Definition statement := Reflection.proposition 6 (Graphs.field mixed 4) circuit.
Definition actual_forward m b : Transfer.closed_at(Transfer.classifier statement m b).
Proof. apply Diagram.compile;intro v;cbn [circuit inputs Diagram.eval].
 destruct(v 0),(v 1),(v 2),(v 3);reflexivity. Defined.
Definition actual_reverse classic m b (term:Transfer.closed_at(Transfer.classifier statement m b)):
 Provable TEA(StandardPart.flat statement) /\ Provable TEA(ea_superexp_translation statement) /\
 Provable TEA(ea_double_superexp_translation statement) :=
 Graphs.reverse_graphs classic mixed circuit m b term.

Definition swapped i := if i=?0 then Rel3 0 (Var 0)(Var 1)(Var 2)
                       else Rel3 0 (Var 1)(Var 0)(Var 2).
Definition commutes := Diagram.arrow(inputs 0)(inputs 1).
Lemma shared_graph_limit : ~ Reflection.independent 3 swapped commutes.
Proof.
 intros all. destruct(all(fun i=>i=?0))as [xs [_ row]].
 pose proof(row 0 ltac:(cbv;lia))as yes;pose proof(row 1 ltac:(cbv;lia))as no.
 change (N.eqb (Ground.assignment xs 0+Ground.assignment xs 1) (Ground.assignment xs 2)=true) in yes.
 change (N.eqb (Ground.assignment xs 1+Ground.assignment xs 0) (Ground.assignment xs 2)=false) in no.
 rewrite N.add_comm in no;congruence.
Qed.
Print Assumptions one.
Print Assumptions closed_class.
Print Assumptions actual_forward.
Print Assumptions actual_reverse.
Print Assumptions shared_graph_limit.
