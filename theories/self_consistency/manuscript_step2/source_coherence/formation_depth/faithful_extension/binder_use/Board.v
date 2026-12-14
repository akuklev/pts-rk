(** The receiver price is fixed before the domain tag is opened. *)
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticTermTowerBounds.
From ManuscriptDomainChoice Require Domain.
From ManuscriptFaithfulBinderUse Require Source.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinderWrites Require AtBinder.
From ManuscriptFaithfulExtension Require Site.
From ManuscriptFaithfulReceiver Require Schedule Scheduled.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews GradeInduction.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptObservationCost Require Import BoundedWalk.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation ext := (binary GExtend).

Record models G (t : env) W P V K U R S H := Models {
 dst : derives G (model W P (Succ W)); six : derives G (TypingProgram.model V P (Succ W) K);
 src : derives G (model U R (Succ U)); donor : derives G (TypingProgram.model S R (Succ U) H);
 rw : le G (Schedule.fee (Scheduled.seed t S)) W; sw : le G (Schedule.fee (Scheduled.seed t S)) V
}.
Lemma move G J f t W P V K U R S H (m : mv G J f) (b : models G t W P V K U R S H) :
 models J (act f t) (rn f W) (rn f P) (rn f V) (rn f K) (rn f U) (rn f R) (rn f S) (rn f H).
Proof.
  destruct b as [r k u h raw sixroom]. constructor.
  - pose proof (m _ r) as row. rewrite model_rename in row. exact row.
  - pose proof (m _ k) as row. rewrite TypingViews.model_ren in row. exact row.
  - pose proof (m _ u) as row. rewrite model_rename in row. exact row.
  - pose proof (m _ h) as row. rewrite TypingViews.model_ren in row. exact row.
  - pose proof (m _ raw) as ro. cbn [rename_formula] in ro.
    rewrite Schedule.levels, ArithmeticTermTowerBounds.iterate_rename in ro. rewrite Schedule.levels. exact ro.
  - pose proof (m _ sixroom) as so. cbn [rename_formula] in so.
    rewrite Schedule.levels, ArithmeticTermTowerBounds.iterate_rename in so. rewrite Schedule.levels. exact so.
Qed.

Section Receiver.
Context G k t tags a c tail W P V K (D E : term) U R S H full mask
 (s : Source.data G k t tags a c tail) (b : models G t W P V K U R S H)
 (chosen : Source.chosen G k t tags a c full mask).
Let z := Scheduled.seed t S.
Let enter := Domain.selection _ _ _ _ _ _ _ _ _ _ _ chosen.
Let number := fst (Physical.from_guards _ _ _ _ (Binders.guard _ _ _ _ _ (Source.guard s))).
Let tr := ArithmeticAdditionCancellation.extend_right G (t 0) S.
Let field x (size : le G x S) := transitive G x S z size (ArithmeticDigitBounds.extend_left G (t 0) S).

Theorem from_prefix (wf : derives G (VariablePremises.wf S H (a 2) D E)) :
 Site.receiver G t W P V K D E full (Binders.dom_value k a) (Schedule.board z).
Proof.
  destruct b as [r k0 u h raw sixroom].
  exact (AtBinder.from_prefix G z t tags (a 0) (a 1) (a 4) (a 2) W P V K D E full
    (Binders.dom_value k a) (Source.world s) enter number r k0 tr
    (field _ (Workspace.field _ _ _ _ _ 1 wf)) (field _ (Workspace.field _ _ _ _ _ 2 wf))
    raw sixroom U R S H u h wf).
Qed.

Theorem with_children q F j (typed : derives G (GradeInduction.typed S H (a 2) D E q full F j)) :
 (Site.receiver G t W P V K D E full (Binders.dom_value k a) (Schedule.board z) *
  derives G (VariablePremises.wf V K (Succ (a 2)) (ext D full) (ext E (Binders.dom_value k a))))%type.
Proof.
  destruct b as [r k0 u h raw sixroom].
  exact (AtBinder.with_children G z t tags (a 0) (a 1) (a 4) (a 2) W P V K D E full
    (Binders.dom_value k a) (Source.world s) enter number r k0 tr
    (field _ (Workspace.field _ _ _ _ _ 1 typed)) (field _ (Workspace.field _ _ _ _ _ 2 typed))
    raw sixroom U R S H q F j u h typed).
Qed.
End Receiver.
