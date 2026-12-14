(** The result classifier in the projecting case is the original left
    argument. Its measured typing is already present in the operand slot. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredCongruence Require Input Projection Selected Rows.
From ManuscriptMeasuredRules Require Classifier Ports.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationPairs Require Conversion.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationOperator Require Side Tiles.
From SourceInduction Require PacketSchedule.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNumericConstructors ArithmeticSubstitutionVariableValues
 ArithmeticTypedSourceApplicationRules ArithmeticCallArguments ArithmeticModelCarrier ArithmeticCallCongruence ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation node:=RuleGraph.application_eq.
Local Abbreviation rn:=rename_term.
Local Abbreviation sort:=(unary TSort).

Lemma left_result G W R a (raw:derives G(model W R(Succ W)))(guard:derives G(Rows.src W R a))
 (family:derives G(Eq(a 5)Selected.fresh)):derives G(Eq(a 10)(a 8)).
Proof.
 eapply(Tiles.open_tables G(Workspace.price W)Zero Zero);intros J f mv S H K sb hb bank.
 pose(dst:=and_left _ _ _ bank). pose proof(mv _ raw)as src;rewrite model_rename in src.
 pose proof(mv _ (Rows.old_cut _ _ _ _ guard))as cut;unfold Rows.sub in cut;rewrite fact_rename in cut;cbn [map rename_term]in cut.
 unfold Workspace.price in dst;rewrite ArithmeticTermTowerBounds.iterate_rename in dst.
 pose(copy:=ArithmeticModelCarrier.original_fact J (rn f W)(Workspace.price(rn f W))(rn f R)S Substitute
  [Zero;rn f(a 8);rn f(a 5);rn f(a 10)](ArithmeticTermTowerBounds.increasing 256 J(rn f W))src dst cut).
 assert(zeroN:derives J(fact S(Succ(Workspace.price(rn f W)))Natural[Zero;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact dst|].
   exact(Workspace.pay J(invoke Natural[Zero;Zero])(fun _=>Zero)(rn f W)ltac:(vm_compute;lia)(fun _=>zero J _)). }
 pose proof(mv _ family)as body;change(derives J(Eq(rn f(a 5))Selected.fresh))in body.
 pose(at0:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
   (eq_reflexivity _ _)body(eq_reflexivity _ _)copy).
 exact(ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ dst zeroN at0).
Qed.

Theorem from_ticket G W R lo out a op arg g (D:Input.data G W R lo out a op arg)
 (rank:derives G(Eq(a 4)(sort g)))(family:derives G(Eq(a 5)Selected.fresh)):
 derives G(PacketSchedule.packet ManuscriptMeasuredRules.Classifier.joint out(Input.root a op arg)(RuleGraph.label node a)).
Proof.
 pose(plain:=Projection.from_ticket G W R lo out a op arg g D rank family).
 pose(bill:=Input.ticket D).
 pose(arg_sides:=Ports.sides G W R lo out node a[op;arg]1 (a 0)(a 1)(a 8)(a 9)(a 4)
                            eq_refl ltac:(cbn;lia)eq_refl bill).
 pose(res:=left_result G W R a(Input.raw D)(Input.guard D)family).
 apply(ManuscriptMeasuredRules.Classifier.put _ _ _ _ _ _ _ _ plain).
 eapply(Side.classify _ _ _ _ _ _ g _ _ (Ports.grow _ _ _ _ _ _ _ _ bill)(Conversion.premise G node a[op;arg]1)).
 eapply Joint.wire;[|exact(and_left _ _ _ arg_sides)].
 apply ArithmeticTypedSourceApplicationRules.tj_equal;[apply eq_reflexivity|apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ res)|exact rank].
Qed.
Print Assumptions left_result.
Print Assumptions from_ticket.
