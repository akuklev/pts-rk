(** Recover the inputs for the second substitution from the original two
    application children, when the operator reads as a lambda. *)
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
 ArithmeticParallelPassObservation ArithmeticDevelopedReadTreeOperatorProduct ArithmeticDevelopedReadTreeOperatorTyping
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin ArithmeticFusedPathDeclarationSortRanks.
Module ArithmeticDevelopedReadTreeApplicationCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation clock:=ArithmeticFusedOperandStamp.row.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation tick:=ArithmeticDevelopedReadTreeClock.line.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation certified:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Section Application.
Context {G Q K F T R b v r j n k E D u fn a W U V ca i cb l raw script fee}
 (M:=dst F T R)(res:sup G Q K M F T R b v r)(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (stamp:derives G(clock Q K M F v r(low Q)))(prev:derives G(tick Q K M F v r(cap Q)j))
 (root:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))(site:derives G(scene Q F v r n k E D u))(fit:derives G(Le j(low Q)))
 (source:derives G(mix Q M j(Succ n)E fn a W U V ca i cb l raw script fee)).

Theorem at_lambda fr d A t ar e x goal
 (left:derives G(row K n k u fn fr d(lam A t)))(right:derives G(row K n k u a ar e x))
 (go:forall J f pr h B,ext G J f->
   derives J(row(rm f K)(rn f n)(rn f k)(rn f u)(pi(rn f U)(rn f V))pr h(pi(rn f A)B))->
   derives J(typed(rm f M)(rn f n)(rn f D)(rn f x)(rn f A))->
   derives J(certified(rm f M)(rn f n)(rn f D)(rn f A)(rn f t)B(rn f ca)(rn f i)(rn f cb)(rn f l))->
   derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticDevelopedReadTreeOperatorProduct.at_grades res fund stamp prev root site fit source goal).
 intros J f pr h L B more product gr.
 pose(rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 pose proof(more _ stamp)as st;rewrite ArithmeticFusedOperandStamp.row_ren in st.
 pose proof(more _ site)as pt;rewrite ArithmeticFusedOperandScene.scene_ren in pt.
 pose proof(more _ source)as src;rewrite ArithmeticFusedPathDeclarationApplicationSource.mixture_ren in src.
 pose proof(more _ left)as lr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in lr.
 pose proof(more _ right)as ar0;rewrite ArithmeticCapturedBinderRows.row_ren in ar0.
 pose(fn0:=ArithmeticDevelopedReadTreeOperatorTyping.operator (F:=rf f F)(T:=rn f T)(R:=rn f R) rs st pt
   (rn f fn)(rn f U)(rn f V)(rn f fr)(rn f d)(lam(rn f A)(rn f t)) pr h L B(rn f ca)(rn f i)(rn f cb)(rn f l)
  (and_left _ _ _ src)lr product gr ltac:(field src)ltac:(field src)).
 pose(arg0:=ArithmeticDevelopedReadTreeOperatorTyping.operand (F:=rf f F)(T:=rn f T)(R:=rn f R) rs st pt
   (rn f a)(rn f U)(rn f V)(rn f ar)(rn f e)(rn f x) pr h L B(rn f ca)(rn f i)(rn f cb)(rn f l)
  (and_left _ _ _ (and_right _ _ _ src))ar0 product gr).
 pose(cv:=ArithmeticFusedRetainedCalleeFormation.invert J _ _ _ _ _ _ _ _ _ _ _
  (ArithmeticFusedPathDeclarationProductRanks.normal rs)fn0 gr).
 pose(ann:=symmetry _ _ _ (and_left _ _ _ cv)).
 pose(pr_eq:=ArithmeticBinaryConstructors.binary_equal J TPi L B (rn f A) B ann(eq_reflexivity _ _)).
 assert(actual:derives J(row(rm f K)(rn f n)(rn f k)(rn f u)(pi(rn f U)(rn f V))pr h(pi(rn f A)B))).
 { apply and_intro;[exact(and_left _ _ _ product)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ product)];eqs]. }
 apply(go J f pr h B more actual).
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ arg0)];eqs|exact(and_right _ _ _ arg0)].
 - apply and_intro;[|exact(and_right _ _ _ cv)].
   exact(ArithmeticFusedPathDeclarationSortRanks.normal J _ _ _ _ _ _ _ _ _ _
      (ArithmeticFusedPathDeclarationProductRanks.compact rs)(ArithmeticFusedPathDeclarationProductRanks.normal rs)
      (ArithmeticFusedPathDeclarationProductRanks.ksize rs)(ArithmeticFusedPathDeclarationProductRanks.paid rs)actual).
Qed.
End Application.
End ArithmeticDevelopedReadTreeApplicationCallee.
Print Assumptions ArithmeticDevelopedReadTreeApplicationCallee.at_lambda.
