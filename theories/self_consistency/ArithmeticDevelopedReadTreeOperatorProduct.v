(** Buy the original operator's dependent product at the application
    predecessor, including the shifted codomain. Both numerical formation
    grades belong to the product actually read in the fixed checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeNodes
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticDevelopedBinderPredecessor ArithmeticDevelopedDeclaredComponentGrades ArithmeticFusedZeroHead ArithmeticFusedOperandScene
 ArithmeticTypingRowDescent ArithmeticDevelopedCompactPackage ArithmeticDevelopedReadTreeClock ArithmeticDevelopedTypingClockOffset
 ArithmeticFusedOperandStamp ArithmeticRankStampNodes ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax
 ArithmeticArgumentPruning ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticDevelopedDestinationQueries
 ArithmeticTypedSourcePackets ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticTypingOffsetParameters
 ArithmeticParallelPassObservation.
Module ArithmeticDevelopedReadTreeOperatorProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation clock:=ArithmeticFusedOperandStamp.row.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation tick:=ArithmeticDevelopedReadTreeClock.line.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Section Application.
Context {G Q K F T R b v r j n k E D u fn a W U V ca i cb l raw script fee}
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (stamp:derives G(clock Q K M F v r(low Q)))(prev:derives G(tick Q K M F v r(cap Q)j))
 (root:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(site:derives G(scene Q F v r n k E D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)E fn a W U V ca i cb l raw script fee)).
Let ft:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ source)).
Let normal:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res ft.

Theorem read_product:derives G(result true K v n k u(pi U V)).
Proof.
 pose(parts:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode(Succ n)U V(ArithmeticFusedPathDeclarationProductRanks.normal res)normal).
 eapply(ArithmeticDevelopedBinderPredecessor.children (lam:=false)(Q:=Q)(F:=F)(T:=T)(R:=R)(budget:=b)(r:=r)(j:=j)(E:=E)(D:=D)(ca:=ca)(B:=sort cb)).
 constructor;[exact res|exact fund|exact stamp|exact prev|exact site|exact fit|exact root| | |].
 - exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 3 ft).
 - eapply ArithmeticFusedPathDeclarationApplicationSource.together;[field source|exact(and_left _ _ _ parts)].
 - eapply ArithmeticFusedPathDeclarationApplicationSource.together;[field source|exact(and_right _ _ _ parts)].
Qed.

Theorem at_grades goal
 (go:forall J f pr d L B,ext G J f->
  derives J(row(rm f K)(rn f n)(rn f k)(rn f u)(pi(rn f U)(rn f V))pr d(pi L B))->
  derives J(grades(rm f M)(rn f n)(rn f D)L B(rn f ca)(rn f i)(rn f cb)(rn f l))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticDevelopedReadTreeWitness.use _ _ _ _ _ _ _ _ _ read_product);intros J f pr d y more rec0.
 pose(row0:=ArithmeticDevelopedReadTreeNodes.compact _ _ _ _ _ _ _ _ _ _ rec0).
 rewrite ArithmeticBinaryConstructors.binary_rename in row0.
 pose(rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 eapply(ArithmeticCapturedPairedBinders.one J(rm f K)false(rn f n)(rn f k)(rn f u)(pi(rn f U)(rn f V))(rn f U)(rn f V)pr d y _
   (ArithmeticFusedPathDeclarationProductRanks.compact rs)(eq_reflexivity _ _)row0).
 intros H g p next fields;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun a=>g(f a));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next).
 pose proof(next _ row0)as row1;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,
    ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in row1.
 pose(same:=and_left _ _ _ (and_right _ _ _ fields)).
 assert(actual:derives H(row(rm fg K)(rn fg n)(rn fg k)(rn fg u)(pi(rn fg U)(rn fg V))(rn g pr)(rn g d)(pi(p 5)(p 6)))).
 { apply and_intro;[exact(and_left _ _ _ row1)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ row1)];eqs]. }
 apply(go H fg(rn g pr)(rn g d)(p 5)(p 6)both actual).
 pose proof(both _ source)as src;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren in src.
 assert(before:derives H(grades(rm fg Q)(Succ(rn fg n))(rn fg E)(rn fg U)(rn fg V)(rn fg ca)(rn fg i)(rn fg cb)(rn fg l))).
 { apply and_intro;apply and_intro;try solve[field src].
   - exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ src)))).
   - exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ src))))). }
 eapply(@ArithmeticDevelopedDestinationQueries.component_grades H(rm fg Q)(rm fg K)(rf fg F)(rn fg T)(rn fg R)(rn fg b)(rn fg v)(rr fg r)
   (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ both res)ltac:(lift both stamp ArithmeticFusedOperandStamp.row_ren)
   (rn fg n)(rn fg k)(rn fg E)(rn fg D)(rn fg u)(pi(rn fg U)(rn fg V))(rn fg U)(rn fg V)(rn fg ca)(rn fg i)(rn fg cb)(rn fg l)
   (rn g pr)(rn g d)(p 5)(p 6)ltac:(lift both site ArithmeticFusedOperandScene.scene_ren)).
 - pose proof(both _ normal)as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf0;exact nf0.
 - apply eq_reflexivity.
 - exact before.
 - exact actual.
Qed.
End Application.
End ArithmeticDevelopedReadTreeOperatorProduct.
Print Assumptions ArithmeticDevelopedReadTreeOperatorProduct.at_grades.
