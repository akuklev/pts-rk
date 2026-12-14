From Stdlib Require Import Arith.PeanoNat Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require FullNATInterpretation.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Pi1Reflection Require DiagramMatrix.
From Pi1Limits Require GroundEmitRules GroundProofRanks GroundProofDiagram GroundProofMatrix
 GroundProofCostTree GroundProofCostPolynomial GroundProofCostDiagram.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.

(** Rank and node count concern one and the same authentic proof tree. *)
Theorem resources phi m stage : exists k C e, forall x c data,
 ~GroundProofMatrix.truth (DiagramMatrix.body (Prefix.stage stage) (FullNATInterpretation.full_nat_translation m phi))
     (GroundProofDiagram.coords x c data) ->
 exists d : @GroundEmitRules.derives 0 [] (neg (Reading.close (Prefix.stage stage) (FullNATInterpretation.full_nat_translation m phi))),
   GroundProofRanks.peak d <= k /\
   GroundProofCostTree.nodes d <= C * S(Nat.max x (Nat.max c data))^e.
Proof.
 pose(g:=Prefix.stage stage);pose(p:=FullNATInterpretation.full_nat_translation m phi).
 pose(P:=GroundProofCostDiagram.budget g p).
 exists (GroundProofDiagram.ceiling g p),(GroundProofCostPolynomial.run P 1),(GroundProofCostPolynomial.degree P).
 intros x c data bad;exists(proj1_sig(GroundProofDiagram.canonical phi m stage x c data bad));split.
 - exact(proj2_sig(GroundProofDiagram.canonical phi m stage x c data bad)).
 - exact(GroundProofCostDiagram.canonical_monomial phi m stage x c data bad).
Qed.
Print Assumptions resources.
