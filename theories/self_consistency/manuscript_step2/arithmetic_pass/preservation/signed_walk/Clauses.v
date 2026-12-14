(** The eleven physical equation clauses, with the original register depth
    identified against the depth before deletion. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticFactTransport ArithmeticPairDeductions ArithmeticBinaryConstructors
  ArithmeticSuccessorDeductions.
From ManuscriptArithmeticEquations Require Import EquationProgram.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptPassSignedCut Require ParentView ContextParent SignedJoins.
From ManuscriptPassSignedWalk Require Import Frame History.
From ManuscriptPassSignedWalk Require UnderParent SignedCases Composition.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Definition is_signed r:=match r with contract|left _|right _=>false|_=>true end.
Definition field r a i:=nth i (EquationProgram.fields r a) Zero.
Lemma depth r a:field r a 0=a 0. Proof. destruct r;reflexivity. Qed.
Lemma adjust G V H b n m key s t (eq:derives G (Eq n m)) (v:derives G (fact H (Succ V) b [n;key;s;t])) :
 derives G (fact H (Succ V) b [m;key;s;t]).
Proof. eapply ArithmeticFactTransport.transport;[|exact v];exact (eq,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,tt)))). Qed.
Lemma next_depth G p n z (eq:derives G (Eq z (Succ n))) :
 derives G (Eq (EquationProgram.inside p z) (Succ (ParentView.index_at (ContextParent.kind p) false n))).
Proof. destruct p;first [exact eq|apply ArithmeticEquality.successor,eq]. Qed.
Theorem run G e r a n root k d u x y
 (beta:forall A b v0 t, derives G (input e false n (SignedRows.contraction A b v0) (SignedRows.redex A b v0) t) ->
    derives G (fact (e 4) (Succ(e 3)) Substitute [Zero;v0;b;t]) ->
    derives G (live e n k d u) -> derives G (substitutions e k u (SignedRows.redex A b v0) t x y) ->
    derives G (answer e false n (SignedRows.contraction A b v0) x y))
 (m:derives G (services e)) (h:derives G (history e root))
 (dep:derives G (Eq (a 0) (Succ n))) (key:derives G (Eq (field r a 1) root))
 (v:derives G (input e (is_signed r) n (field r a 1) (field r a 2) (field r a 3)))
 (state:derives G (live e n k d u)) (subs:derives G (substitutions e k u (field r a 2) (field r a 3) x y))
 (kids:TypingViews.premises G (e 2) (Succ(e 1)) (EquationProgram.child r a))
 (ext:TypingViews.premises G (e 4) (Succ(e 3)) (EquationProgram.syntax r a)):
 derives G (answer e (is_signed r) n (field r a 1) x y).
Proof.
 destruct r as [|p|p| | | |].
 - exact (beta (a 1) (a 2) (a 3) (a 4) v (ext 3 _ _ eq_refl) state subs).
 - eapply (UnderParent.parent G p true e root n k d u (a 1) (a 4) (a 2) (a 3) x y m h);
     [eapply right_equality;[exact key|apply ArithmeticBinaryConstructors.first_bound]|destruct p;exact v|
      exact (adjust _ _ _ _ _ _ _ _ _ dep (kids 0 _ _ eq_refl))|exact state|destruct p;exact subs].
 - eapply (UnderParent.parent G p false e root n k d u (a 2) (a 1) (a 3) (a 4) x y m h);
     [eapply right_equality;[exact key|apply ArithmeticBinaryConstructors.second_bound]|destruct p;exact v|
      exact (adjust _ _ _ _ _ _ _ _ _ (next_depth G p n _ dep) (kids 0 _ _ eq_refl))|exact state|destruct p;exact subs].
 - exact (SignedCases.refl _ _ _ _ _ _ _ _ _ m v state subs).
 - eapply (SignedCases.unary G e false root (a 1) n k d u (a 2) (a 3) x y m h);
     [eapply right_equality;[exact key|apply ArithmeticPairDeductions.right_bound]|
      exact (adjust _ _ _ _ _ _ _ _ _ dep (kids 0 _ _ eq_refl))|exact state|exact subs].
 - eapply (SignedCases.unary G e true root (a 1) n k d u (a 2) (a 3) y x m h);
     [eapply right_equality;[exact key|apply ArithmeticPairDeductions.right_bound]|
      exact (adjust _ _ _ _ _ _ _ _ _ dep (kids 0 _ _ eq_refl))|exact state|
      exact (and_intro _ _ _ (and_right _ _ _ subs) (and_left _ _ _ subs))].
 - eapply (SignedCases.trans G e root (a 1) (a 2) n k d u (a 3) (a 5) (a 4) x y m h);
     [eapply right_equality;[exact key|apply ArithmeticBinaryConstructors.first_bound]|
      eapply right_equality;[exact key|apply ArithmeticBinaryConstructors.second_bound]|
      exact (adjust _ _ _ _ _ _ _ _ _ dep (kids 0 _ _ eq_refl))|
      exact (adjust _ _ _ _ _ _ _ _ _ dep (kids 1 _ _ eq_refl))|exact state|exact subs].
Qed.
Print Assumptions run.
