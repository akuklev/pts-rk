(** Physical rule 12. Both domain endpoints come from its first equality
    child. The right family is transported from the original left extension
    to the right extension before the two product nodes are written. *)
From Stdlib Require Import List Lia.
From ManuscriptProductFinish Require Install Publish.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptBinderBudget Require Wide.
From ManuscriptChangedBinders Require Typed Change Funding Window.
From ManuscriptChangedDomain Require Guards Finish.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticScopeConstructors ArithmeticTermTowerBounds ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation op:=RuleGraph.product_eq.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).

Theorem physical : Intake.use true.
Proof.
 intros G W R lo out a g k p q b S v opcode ps c M raw guard grow key bill src small data.
 change(derives G(RuleGraph.guard W R op a)) in guard.
 pose(s0:=Fields.bounded G W R true a g k guard (Fields.product_source G W R a guard)).
 assert(sm:Workspace.small G v lo) by (intro i;exact(transitive _ _ _ _ (s0 i)grow)).
 pose(h:=Window.window(RuleGraph.key op a)[p;q]).
 pose(h4:=Window.wrap G(RuleGraph.label op a)(RuleGraph.key op a)[p;q]).
 assert(paid:le G(Succ h)c) by (exact(transitive _ _ _ _ (Walk.levels G 1 4 h ltac:(lia))h4)).
 pose(cl:=transitive _ _ _ _ key grow).
 pose(hlo:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ paid)cl).
 pose(delta:=Intake.domain_tree _ _ _ _ _ _ _ _ _ data).
 pose(dom:=Intake.domains _ _ _ _ _ _ _ _ _ data).
 pose(fam:=Intake.bodies _ _ _ _ _ _ _ _ _ data).
 pose(wb:=transitive _ _ _ _ grow(ArithmeticTermTowerBounds.increasing 512 G lo)).
 pose(edge:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wb M raw delta).
 pose(beta0:=Guards.beta _ _ _ _ src).
 pose(rm:=ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G lo).
 assert(ty:derives G(fact S(Succ(Funding.source lo))Scope[Succ(v 2);U(v 11)])).
 { apply(ArithmeticScopeConstructors.leaf G false _ _ _ _ _ raw beta0(eq_reflexivity _ _)).
   exact(transitive _ _ _ _ (Workspace.pay G(invoke Scope[Succ(Var 2);U(Var 11)])v lo ltac:(vm_compute;lia)sm)rm). }
 pose(xf:=transitive _ _ _ _ (sm 7)(ArithmeticTermTowerBounds.increasing 256 G lo)).
 pose(tf:=Workspace.pay G(U(Var 11))v lo ltac:(vm_compute;lia)sm).
 pose(D:=Change.Input G lo S v p q h(v 7)(U(v 11))raw src edge
  (Change.slots G(RuleGraph.key op a)[p;q]0 1 p q eq_refl eq_refl)hlo(fun i _=>sm i)
  (Guards.family' _ _ _ _ src)ty xf tf).
 pose(changed:=Change.run G lo S v p q h(v 7)(U(v 11))W R D
  (and_left _ _ _ dom)(and_right _ _ _ dom)(inl(and_right _ _ _ fam))).
 exact(Publish.write G W R lo S out v p q h c M raw grow cl paid
  (Window.slot G _ [p;q]0 p eq_refl)(Window.slot G _ [p;q]1 q eq_refl)
  bill src small delta dom(and_left _ _ _ fam)changed).
Qed.

Theorem at_rule : Wide.at_rule Classifier.joint RuleGraph.product_eq.
Proof. exact(Intake.product physical). Qed.
Print Assumptions physical.
Print Assumptions at_rule.
