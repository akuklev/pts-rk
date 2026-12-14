(** Signed constructors over substituted endpoints. The stored midpoint is
    the same wire in both children. Recursive keys share one finite width. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTermTowerBounds.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptPassSignedCut Require Import PaidStep ContextParent.
From AgreementIntegration Require AgreementApplicationBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation six V H W R:=(TypingProgram.model V R (Succ W) H).
Local Abbreviation row V H op xs:=(fact H (Succ V) op xs).
Local Abbreviation fit G d xs:=(Workspace.small G (fun i=>nth i xs Zero) d).
Local Abbreviation room b t V:=(Le (Workspace.price (cap b t)) V).
Local Lemma bounded_key G b top e x (key:derives G (Le e top)) (f:derives G (funds b e x)):
 derives G (Le x (cap b top)).
Proof. exact (AgreementApplicationBudget.bound _ _ _ _ (AgreementApplicationBudget.widen _ _ _ _ _ key f)). Qed.
Local Lemma within G b top x (h:derives G (Le x b)) : derives G (Le x (cap b top)).
Proof. exact (transitive _ _ _ _ h (ContextParent.base_le G b top)). Qed.
Local Ltac register base top := first [assumption|apply (within _ base top);assumption|apply zero].
Lemma reflexive_row G V H W R b top n t x (m:derives G (six V H W R)) (space:derives G (room b top V))
  (bn:derives G (Le n b)) (bx:derives G (Le x b)) (scope:derives G (row W R Scope [n;x])):
 derives G (ticket Tree V H b (unary ERefl t) n x x).
Proof.
  pose (a:=fun i=>nth i [n;x] Zero).
  assert (s:Workspace.small G a (cap b top)).
  { intros [|[|i]];cbn [a nth];first [solve [register b top]|destruct i;apply zero]. }
  pose (d:=EquationStorage.store G V R (Succ W) H (cap b top) EquationProgram.refl a m s space
    (eq_reflexivity _ _) (and_intro _ _ _ scope (eq_reflexivity _ _))).
  eapply PaidStep.put;[|exact (fst d)].
  apply AgreementApplicationBudget.unary_grow,AgreementApplicationBudget.base_fund,bx.
Qed.

Definition wrap (reverse:bool):=if reverse then EquationProgram.sym else EquationProgram.reduce.
Definition wrap_tag (reverse:bool):=if reverse then ESym else EReduce.
Definition input_op (reverse:bool):=if reverse then Tree else Context.
Lemma unary_row G reverse V H W R b top n key d x y
  (m:derives G (six V H W R)) (space:derives G (room b top V))
  (bn:derives G (Le n b)) (bx:derives G (Le x b)) (by0:derives G (Le y b))
  (key_b:derives G (Le key top)) (fund:derives G (funds b key d)) (child:derives G (row V H (input_op reverse) [n;d;x;y])):
 derives G (ticket Tree V H b (unary (wrap_tag reverse) key) n (if reverse then y else x) (if reverse then x else y)).
Proof.
  pose (bd:=bounded_key _ _ _ _ _ key_b fund).
  pose (a:=fun i=>nth i [n;d;x;y] Zero).
  assert (s:Workspace.small G a (cap b top)).
  { intros [|[|[|[|i]]]];cbn [a nth];first [solve [register b top]|destruct i;apply zero]. }
  pose (write:=EquationStorage.store G V R (Succ W) H (cap b top) (wrap reverse) a m s space).
  apply (PaidStep.put _ _ _ _ _ _ _ _ _ (unary (wrap_tag reverse) d)
    (AgreementApplicationBudget.unary_grow _ _ _ _ _ _ fund)).
  destruct reverse;exact (fst (write (and_intro _ _ _ child (eq_reflexivity _ _)) (eq_reflexivity _ _))).
Qed.

Theorem trans_rows G V H W R b top n e f d j x v y (m:derives G (six V H W R)) (space:derives G (room b top V))
  (bn:derives G (Le n b)) (bx:derives G (Le x b)) (bv:derives G (Le v b)) (by0:derives G (Le y b))
  (et:derives G (Le e top)) (ft:derives G (Le f top)) (fd:derives G (funds b e d)) (fj:derives G (funds b f j))
  (l:derives G (row V H Tree [n;d;x;v])) (r:derives G (row V H Tree [n;j;v;y])):
 derives G (ticket Tree V H b (binary ETrans e f) n x y).
Proof.
  pose (pd:=bounded_key _ _ _ _ _ et fd). pose (pj:=bounded_key _ _ _ _ _ ft fj).
  pose (a:=fun i=>nth i [n;d;j;x;v;y] Zero).
  assert (s:Workspace.small G a (cap b top)).
  { intros [|[|[|[|[|[|i]]]]]];cbn [a nth];first [solve [register b top]|destruct i;apply zero]. }
  pose (out:=EquationStorage.store G V R (Succ W) H (cap b top) EquationProgram.trans a m s space
    (and_intro _ _ _ l (and_intro _ _ _ r (eq_reflexivity _ _))) (eq_reflexivity _ _)).
  exact (PaidStep.put _ _ _ _ _ _ _ _ _ _ (AgreementApplicationBudget.binary_grow _ _ _ _ _ _ _ _ fd fj) (fst out)).
Qed.
Print Assumptions reflexive_row.
Print Assumptions unary_row.
Print Assumptions trans_rows.
