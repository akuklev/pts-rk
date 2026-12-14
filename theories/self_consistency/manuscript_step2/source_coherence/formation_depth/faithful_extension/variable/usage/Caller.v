(** Write a variable whose literal context child is the physical extension.
    The two transformed contexts use the declaration selected at that child. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticTermTowerBounds.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOffer Require Measured.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptHeightEquality Require Formation TraceEntry.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptSourceTyping Require PhysicalWrites.
From ManuscriptLookupExtension Require Step.
From ManuscriptLookupCaller Require ContextChild Writer.
From ManuscriptFaithfulExtension Require Site Bindings Endpoint.
From ManuscriptFaithfulVariable Require Endpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := (binary GExtend).
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation row W R := (fact R (Succ W)).

Definition variable (a : env) code index X : env := fun i =>
 nth i [a 3; ext (a 1) (a 4); Succ (a 2); Zero; code; index; X] Zero.

Section Extension.
Context G t tags a c W P S J D E A g b
 (extension : Bindings.data G t tags a c W P S J D E A g b).
Variables code index X : term.
Let v := variable a code index X.
Let child := Step.parent a c.

Theorem paired base V H L K Z
 (six : derives G (TypingProgram.model V P (Succ W) H))
 (labels : derives G (CertificateLabels.model L K))
 (vfit : le G (PhysicalWrites.width base) V) (lfit : le G (PhysicalWrites.width base) L)
 (sfit : le G S base)
 (guards : derives G (RuleGraph.guard (t 20) (t 21) RuleGraph.variable v))
 (ctx : derives G (row S J Children [Succ (a 2);ext D A;ext E g]))
 (old : derives G (row (t 20) (t 21) Tree [ContextChild.node v child;RuleGraph.label RuleGraph.variable v]))
 (occ : derives G (PhysicalOccurrence.occurs (t 20) (t 8) (ContextChild.node v child)))
 (use : forall I f, mv G I f -> forall fields,
   derives I (ManuscriptFormationOffer.Measured.data (act f (Writer.input t tags v child)) fields) ->
   derives I (Writer.linked (rn f (t 0)) (rn f tags) (act f v) (rn f child)
     (rn f V) (rn f H) (rn f L) (rn f K) (rn f (ext D A)) (rn f (ext E g))
     (fields 2) (fields 4)) -> derives I (rename_formula f Z)) : derives G Z.
Proof.
  pose (src := Bindings.original extension). pose (dst := Bindings.receiver extension).
  pose (entry := Site.entry _ _ _ _ _ src).
  pose (first := and_left _ _ _ entry).
  pose (digit := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry))).
  pose (grow := Formation.original_width G (TraceEntry.initial t) (t 0) first digit).
  pose (promoted := Carriers.guards G _ _ _ _ RuleGraph.variable v
    (Site.source _ _ _ _ _ src) (Site.trace_raw _ _ _ _ _ src) grow guards).
  pose (fund := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (Site.payment dst)))).
  pose (room := transitive G b S base
    (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b) fund) sfit).
  exact (ManuscriptFaithfulVariable.Endpoint.paired G t tags v child base W P S J V H L K
    (ext D A) (ext E g) Z (Site.destination dst) (Site.included dst)
    (Agreement.tagger _ _ _ (Site.world src)) (Site.grades dst) six labels vfit lfit
    (transitive _ _ _ _ (Site.raw_room dst) room) (transitive _ _ _ _ (Site.tag_room dst) room)
    sfit promoted ctx (ManuscriptFaithfulExtension.Endpoint.from_parent _ _ _ _ _ _ _ _ _ _ _ _ _ _ extension)
    entry old occ use).
Qed.
End Extension.
Print Assumptions paired.
