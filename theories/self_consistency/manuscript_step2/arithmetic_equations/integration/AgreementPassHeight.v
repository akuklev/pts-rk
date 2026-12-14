(** One workspace stage for each visited level of the original marked term.
    Products are frozen, abstraction annotations are retained, and application
    children share the predecessor digit. *)
From Stdlib Require Import List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticOrderDeductions ArithmeticCheckerFacts ArithmeticCheckerProgram.
From ManuscriptWeakHead Require Import TaggedSyntax ActiveLabels PassMachine.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews LinkLeaves Layers PassRows PassInduction TotalPass PassStep PassExistenceStep.
From ManuscriptArithmeticEquations Require Import AgreementBounds AgreementNames AgreementScope.
From AgreementIntegration Require Import AgreementPassLayer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation wire t:= (encode_term (full (subject t))).
Local Abbreviation marks t:= (encode_term (labels t)).
Fixpoint stages {n} (t:marked n) : nat :=match t with
 | mlam _ _ _ b=>S (stages b) | mapp f u=>S (Nat.max (stages f) (stages u)) | _=>1 end.
Lemma stages_size n (t:marked n):stages t<=code_size (wire t).
Proof. induction t;cbn [stages subject full encode_term code_size];lia. Qed.
Local Ltac pick h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pick r].
Local Ltac sizes:=cbn [subject full labels stages encode_term code_size] in *;lia.
Local Ltac frozen_row e lay q args :=
 lazymatch goal with |- derives ?G (outcome ?p _ _ ?n ?s ?h) =>
 eapply (PassStep.base_case G e (numeral n) (degree p) (literal s) (literal h) (frozen q) args) end;
 [exact lay|reflexivity|unfold valid,instructions;cbn;auto 8|reflexivity|reflexivity|reflexivity|reflexivity| | |].
Theorem run_marked n (t:marked n):forall B j,
 n+code_size (wire t)<=B -> n+code_size (marks t)<=B -> stages t<=j ->
 forall G p a y,derives G(position p B j a y)->derives G(outcome p a y n (wire t) (marks t)).
Proof.
 induction t as [n r|n r s A C|n i|n r s A body child|n f left u right];
 intros B [|j] sw sl time G p a y funding;try (exfalso;cbn [stages] in time;lia);
 eapply (consume B j _ _ _);try exact funding.
 all: intros J q b t g z a1 y1 prior layer0 seed_in;
 pose (env:=carriers q b t g z a1 y1);
 assert (room:derives J(Le (scope_width B)b)) by
 (eapply ArithmeticOrderDeductions.transitive;[|exact seed_in];pick prior);
 assert (degree_in:derives J(Le (degree q)b)) by
 (eapply ArithmeticOrderDeductions.transitive;[|exact seed_in];
 let bg:=constr:(and_left _ _ _ prior) in pick bg);
 pose (scope:=scope_row J B b t (previous layer0) room).
 all: assert (field_room:forall c,code_size c<=B->derives J(Le(literal c)b)) by
 (intros c small;eapply ArithmeticOrderDeductions.transitive;[|exact room];
  apply fit_order;eapply fit_weaken;[|exact (fit_literal J B c small)];lia).
 - frozen_row env layer0 universe [degree q;nc r;Zero;quoted_term (@𝓤 nat n 0)].
   + cbn [limits];repeat split;first [exact degree_in|apply ArithmeticOrderDeductions.zero|apply field_room;sizes].
   + apply scope;exact sw.
   + apply scope;exact sl.
 - frozen_row env layer0 pi [degree q;quoted_term (Syntax.app (tags r s) (full A));quoted_term (full C);quoted_term (@𝓤 nat n 0)].
   + cbn [limits];repeat split;first [exact degree_in|apply field_room;sizes].
   + apply scope;exact sw.
   + apply scope;exact sl.
 - frozen_row env layer0 index [degree q;nc (fin_number i);Zero;quoted_term (@var nat n i)].
   + cbn [limits];repeat split;first [exact degree_in|apply ArithmeticOrderDeductions.zero|apply field_room;sizes].
   + apply scope;exact sw.
   + apply scope;exact sl.
 - eapply (PassExistenceStep.binder J env (numeral n) (degree q)
     (quoted_term (full A)) (quoted_term (full (subject body))) (quoted_term (@tags n r s)) (quoted_term (labels body)));
   [exact layer0|exact degree_in|apply scope;sizes|apply (scope (S n));sizes|apply scope;sizes|apply (scope (S n));sizes|].
   apply (child B j);try sizes;exact prior.
 - eapply (PassExistenceStep.application J env (numeral n) (degree q)
     (literal (wire f)) (literal (wire u)) (literal (marks f)) (literal (marks u)));
   [exact layer0|exact degree_in| | |].
   + cbn [limits];repeat split;apply field_room;sizes.
   + apply (left B j);try sizes;exact prior.
   + apply (right B j);try sizes;exact prior.
Defined.
Print Assumptions run_marked.
