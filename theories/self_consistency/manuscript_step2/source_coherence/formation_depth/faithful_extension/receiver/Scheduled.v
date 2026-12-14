(** Choose the common budget from the physical prefix row and the original
    trace. The raw donor width and the entering formation's proof code are
    private to their respective donors. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptFormedBinder Require FormationChoice.
From ManuscriptFaithfulExtension Require Site.
From ManuscriptFaithfulReceiver Require Schedule Receiver.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptObservationCost Require Import BoundedWalk.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Definition seed (t:env) S:=Add(t 0)S.
Section Scheduled.
Variables (G:list formula)(t:env)(tags:term)(a:env)(c W P V K D E A g U R S H:term).
Context (site:Site.original G t tags a c)
 (enter:FormationChoice.selected G t tags(a 0)(a 1)(a 4) A g)
 (destination:derives G(model W P(Succ W)))(six:derives G(TypingProgram.model V P(Succ W)K))
 (source:derives G(model U R(Succ U)))(donor:derives G(TypingProgram.model S R(Succ U)H))
 (raw_room:le G(Schedule.fee(seed t S))W)(six_room:le G(Schedule.fee(seed t S))V).
Local Definition trace_fit:le G(t 0)(seed t S):=ArithmeticAdditionCancellation.extend_right _ _ _.
Local Definition field x (size:le G x S):le G x(seed t S):=
 transitive _ _ _ _ size(ArithmeticDigitBounds.extend_left G(t 0)S).

Theorem from_prefix (prefix:derives G(VariablePremises.wf S H(a 2)D E)):
 Site.receiver G t W P V K D E A g(Schedule.board(seed t S)).
Proof.
 exact(Receiver.from_wf G(seed t S)t tags a c W P V K D E A g site enter destination six
  trace_fit(field _ (Workspace.field _ _ _ _ _ 1 prefix))(field _ (Workspace.field _ _ _ _ _ 2 prefix))
  raw_room six_room U R S H source donor prefix).
Qed.

Theorem from_declaration q F j (typing:derives G(GradeInduction.typed S H(a 2)D E q A F j)):
 (Site.receiver G t W P V K D E A g(Schedule.board(seed t S)) *
 derives G(VariablePremises.wf V K(Succ(a 2))(ext D A)(ext E g)))%type.
Proof.
 exact(Receiver.with_children G(seed t S)t tags a c W P V K D E A g site enter destination six
  trace_fit(field _ (Workspace.field _ _ _ _ _ 1 typing))(field _ (Workspace.field _ _ _ _ _ 2 typing))
  raw_room six_room U R S H q F j source donor typing).
Qed.
End Scheduled.
Print Assumptions from_prefix.
Print Assumptions from_declaration.
