(** Reachable full classifiers. The vertices are the classifier codes
    themselves. A conversion edge reads both Church erasures and the
    actual serialized raw equation from the six-rule checker table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticHornProofs ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornConstruction ArithmeticPositiveClosureSyntax ArithmeticFiniteLeastRelation
 ArithmeticFiniteSetActions ArithmeticFiniteComprehension ArithmeticPositiveActions ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.
From ManuscriptArithmeticEquations Require Import EquationRows.
From ManuscriptArithmeticTyping Require Import TypingProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition seed := ArithmeticRelativeHornSyntax.Rule {|head:=sort (Var 0);premises:=[];guards:=[]|} 0.
Definition arrow := ArithmeticRelativeHornSyntax.Rule {|head:=Var 1;premises:=[Var 0;
 invoke Code [Var 2;Var 0;Var 4];invoke Code [Var 2;Var 1;Var 5];invoke Tree [Var 2;Var 3;Var 4;Var 5]];guards:=[]|} 1.
Definition graph := [seed;arrow].
Definition model V H K := ArithmeticPositiveClosureSyntax.least
 (operator graph (shift_term V) (shift_term H) (shift_term (Succ V))) K (Succ V).
Definition vertex V K T := And (Le (Succ T) (Succ V)) (ArithmeticFiniteComprehension.member K T).
Definition build G V H : derives G (BEx (ArithmeticFiniteSetActions.capacity (Succ V))
 (model (shift_term V) (shift_term H) (Var 0))).
Proof.
 pose proof (ArithmeticFiniteLeastRelation.construct_least G
 (operator graph (shift_term V) (shift_term H) (shift_term (Succ V))) (Succ V) (operator_bounded _ _ _ _)) as M.
 unfold ArithmeticPositiveActions.insert in M;rewrite ArithmeticRelativeHornActions.operator_rename in M;exact M.
Defined.
Lemma lift_model V H K f : rename_formula f (model V H K)=model (rename_term f V) (rename_term f H) (rename_term f K).
Proof.
 unfold model;rewrite ArithmeticPositiveClosureSyntax.least_rename,
 (ArithmeticRelativeHornActions.operator_rename graph V H (Succ V) f);reflexivity.
Qed.
Lemma start G V H K i (M:derives G(model V H K)) (room:derives G(Le (sort i) V)):
 derives G(vertex V K (sort i)).
Proof.
 eapply (ArithmeticRelativeHornConstruction.instance G graph seed 0 V H (Succ V) K (Succ V) (fun _=>i));
 [reflexivity|exact M| |apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|
  apply ArithmeticSuccessorDeductions.successor_monotone,room].
 intros _ _; eapply ArithmeticOrderDeductions.transitive; [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact room].
Defined.
Lemma cross G V H K n A B p a b (M:derives G (model V H K)) (old:derives G(vertex V K A))
 (src:derives G(fact H (Succ V) Code [n;A;a])) (dst:derives G(fact H (Succ V) Code [n;B;b]))
 (certificate:derives G(fact H (Succ V) Tree [n;p;a;b])) : derives G(vertex V K B).
Proof.
 pose (v:=fun i=>nth i [A;B;n;p;a;b] Zero).
 assert (range:forall i,i<6->derives G (Le (v i) V)).
 { intros [|[|[|[|[|[|i]]]]]] l;try lia;apply ArithmeticDiscreteOrder.reflects;
   first [exact (field_bound _ _ _ _ _ 1 src)|exact (field_bound _ _ _ _ _ 1 dst)|
   exact (field_bound _ _ _ _ _ 0 src)|exact (field_bound _ _ _ _ _ 1 certificate)|
   exact (field_bound _ _ _ _ _ 2 src)|exact (field_bound _ _ _ _ _ 2 dst)]. }
 eapply (ArithmeticRelativeHornConstruction.instance G graph arrow 1 V H (Succ V) K (Succ V) v);
  [reflexivity|exact M|exact range|apply eq_reflexivity|apply eq_reflexivity| | |
   exact (field_bound _ _ _ _ _ 1 dst)].
 - change (derives G (And (inst A (ArithmeticHornInstanceSyntax.predicate K (Succ V))) (Eq Zero Zero))).
   rewrite ArithmeticHornInstanceSyntax.predicate_inst;apply and_intro;[exact old|apply eq_reflexivity].
 - pose proof (EquationRows.values G H (Succ V) [(Code,[n;A;a]);(Code,[n;B;b]);(Tree,[n;p;a;b])]
     (and_intro _ _ _ src (and_intro _ _ _ dst (and_intro _ _ _ certificate (eq_reflexivity _ Zero))))) as D;exact D.
Defined.
Print Assumptions build.
Print Assumptions cross.
