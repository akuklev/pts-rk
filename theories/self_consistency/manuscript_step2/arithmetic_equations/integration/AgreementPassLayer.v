(** Withdraw a single scheduled workspace for a quoted source constructor.
    The predecessor stage is available independently of the numerical code. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCallSyntax ArithmeticLogicalDeductions
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFiniteSetActions ArithmeticSourceModelWitnesses StructuralCodes.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews Layers PassInduction PassFunding TotalPass.
From ManuscriptArithmeticEquations Require Import AgreementScope AgreementNames AgreementOriginalInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Ltac pick h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in pick r].
Local Ltac component i h:=lazymatch i with 0=>exact(and_left _ _ _ h)|S ?j=>let r:=constr:(and_right _ _ _ h) in component j r end.
Local Ltac tail_at i h:=lazymatch i with 0=>exact h|S ?j=>let r:=constr:(and_right _ _ _ h) in tail_at j r end.
Definition position p B j a y:=And(background p)(And(Le (scope_width B)(seed p))
 (And(Le (numeral j)(height p))(And(Le a(PassInduction.ceiling p))
 (And(digit(ledger p)(bits p)(numeral j)a)(old a y))))).
Lemma position_ren p B j a y f : rename_formula f (position p B j a y)=position (act(rn f)p) B j (rn f a)(rn f y).
Proof. unfold position,old,scope_width;cbn [rename_formula];rewrite bg_ren,model_rename,
 ArithmeticBoundedDigitSubstitution.bounded_digit_rename,!ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Definition outcome p a y n s h:=output p a y (numeral n)(literal s)(literal h).
Lemma outcome_ren p a y n s h f:rename_formula f(outcome p a y n s h)=outcome (act(rn f)p)(rn f a)(rn f y)n s h.
Proof. unfold outcome;rewrite output_ren,!literal_ren,ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.

Section OneConstructor.
Variables (B j n:nat)(s h:code).
Context (build:forall G p b t g z a y,derives G(position p B j b t) ->
 layer G (carriers p b t g z a y) -> derives G(Le(seed p)b) -> derives G(outcome p a y n s h)).
Lemma paid G p a y b t g z (X:derives G(position p B (S j) a y))
 (P:derives G(rates p (numeral j) a b g))(C:derives G(Le b(PassInduction.ceiling p)))
 (T:derives G(old b t))(Z:derives G(old g z)):derives G(outcome p a y n s h).
Proof.
 pose (bg:=and_left _ _ _ X).
 apply (build G p b t g z a y).
 - unfold position;do 2 (apply and_intro;[pick X|]).
   apply and_intro;[eapply ArithmeticCallBounds.forget_successor;pick X|].
   apply and_intro;[exact C|apply and_intro;[pick P|exact T]].
 - constructor;cbn [carriers nth];[component 0 bg|component 1 bg|exact T|exact Z|tail_at 5 X|component 3 P|component 4 P|component 5 P|component 6 P|component 7 P|tail_at 8 P].
 - pick P.
Defined.
Lemma purchase G p a y b g (X:derives G(position p B (S j) a y))
 (P:derives G(rates p (numeral j) a b g))(C:derives G(Le b(PassInduction.ceiling p))):derives G(outcome p a y n s h).
Proof.
 eapply (open_original G b);intros J f m t T _;rewrite outcome_ren.
 pose proof(m _ X)as X1;rewrite position_ren in X1.
 pose proof(m _ P)as P1;rewrite rates_ren,ArithmeticCallSyntax.numeral_rename in P1.
 eapply (open_original J (rn f g));intros K l v z Z _;rewrite outcome_ren.
 pose proof(v _ X1)as X2;rewrite position_ren in X2.
 pose proof(v _ P1)as P2;rewrite rates_ren,ArithmeticCallSyntax.numeral_rename in P2.
 pose proof(v _ T)as T2;unfold old in T2;rewrite model_rename in T2.
 eapply paid;[exact X2|exact P2|exact(v _ (m _ C))|exact T2|exact Z].
Defined.
Theorem consume G p a y (X:derives G(position p B (S j) a y)):derives G(outcome p a y n s h).
Proof.
 pose(bg:=and_left _ _ _ X).
 assert(I:derives G(Le(numeral j)(PassInduction.ceiling p))).
 { eapply ArithmeticOrderDeductions.transitive;[eapply ArithmeticCallBounds.forget_successor;pick X|pick bg]. }
 assert(F:derives G(funds p (numeral j) a)) by (apply withdraw;[pick bg|exact I|pick X|pick X|pick X]).
 eapply (open_funds _ _ _ _ _ F);intros J f m b g C P;rewrite outcome_ren.
 pose proof(m _ X)as X1;rewrite position_ren in X1;rewrite ArithmeticCallSyntax.numeral_rename in P.
 eapply purchase;[exact X1|exact P|exact C].
Defined.
End OneConstructor.
Print Assumptions consume.
