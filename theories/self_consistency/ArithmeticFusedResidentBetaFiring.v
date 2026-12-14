(** Recover the actual body classifier and its two sort grades at a physical beta firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedResidentSelectedGrades ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandScene ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationSourceGrade ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticProjectedBinderOffsets
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin ArithmeticFusedSortGradeInduction ArithmeticRankedLookupInterfaces ArithmeticRankStampNodes
 ArithmeticTypedSourceTransfer ArithmeticTypingOffsetSetup ArithmeticCapturedBetaEndpoint ArithmeticFusedFutureTypedBinder ArithmeticSourceStageSelection ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticParallelPassObservation
 ArithmeticSourceModelWitnesses ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCapturedSelectedHead ArithmeticFusedPathDeclarationVariableRank
 ArithmeticFusedReadFiringGrades ArithmeticFusedBinderOperatorOrigin ArithmeticCapturedInnerReadCases ArithmeticFusedPathDeclarationApplicationSource ArithmeticJointBetaInputs
 ArithmeticTypingRowDescent ArithmeticTypingOffsetParameters ArithmeticSelectedDeclarationTransport ArithmeticTypedProductGrades ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticFusedResidentBetaCallee ArithmeticFusedBinderSelectedGrades.
Module ArithmeticFusedResidentBetaFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation site:=ArithmeticFusedOperandScene.scene. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation get Q C k X:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;X]).
Local Abbreviation raw Q k u t x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;t;x]).
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation beta:=(ArithmeticCapturedInnerReadCases.result ArithmeticCapturedInnerReadCases.Beta).
Local Abbreviation bounds:=ArithmeticTypedProductGrades.bounds. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Local Abbreviation callee:=ArithmeticFusedResidentBetaCallee.callee.

Theorem origin G Q K N F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr ar h y w Z (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (normal:derives G(nf N(Succ n)(app f a)))(src:derives G(mix Q N j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (sub:derives G(raw M k u f fr))(edge:derives G(beta M n fr ar h y w))
 (go:forall J g,mv G J g->derives J(get(rename_parameters g Q)(rn g C)(rn g k)(pi(rn g U)(rn g V)))->
 derives J(Eq(rn g u)(lam(rn g(w 2))(rn g(w 3))))->derives J(rename_formula g Z)):derives G Z.
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(iq:=ArithmeticFusedPathDeclarationProductRanks.incl rs).
 pose(fn:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src))).
 pose(hit:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edge))).
 assert(actual:derives G(raw M k u f(lam(w 2)(w 3)))) by(eapply ArithmeticFactTransport.transport;[|exact sub];eqs).
 pose(neg:=ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.normal rs)normal).
 eapply(ArithmeticCapturedSelectedHead.selected G M(Succ n)C f(pi U V)k u(w 2)(w 3)_ mm
 (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ iq fn)neg actual).
 intros J g name more ident index value;eapply(go J g more);[|exact value].
 pose(step:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs).
 pose(jcfg:=ArithmeticFusedPathDeclarationProductRanks.ready step).
 pose proof(more _ fn)as old;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in old.
 assert(vty:derives J(ty(rename_parameters g Q)(Succ(rn g n))(rn g C)(var name)(pi(rn g U)(rn g V))))
 by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 eapply ArithmeticFusedPathDeclarationVariableRank.lookup;[exact(and_left _ _ _ jcfg)|exact(and_left _ _ _ (and_right _ _ _ jcfg))|exact(ArithmeticFusedPathDeclarationProductRanks.incl step)|exact vty|exact index].
Qed.

Theorem fired G Q K N F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr ar h y w (M:=dst F T R)
 (rs:res G Q K N F T R budget v r)(loc:derives G(site Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (normal:derives G(nf N(Succ n)(app f a)))(src:derives G(mix Q N j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (sub:derives G(raw M k u f fr))(edge:derives G(beta M n fr ar h y w)):
 derives G(And(bounds av bv(r 8))(callee M n D(w 2)(w 3)ca av cb bv)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(iq:=ArithmeticFusedPathDeclarationProductRanks.incl rs).
 pose(choice:=ArithmeticFusedBinderOperatorOrigin.at_copy G Q K N F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr fr rs loc fit normal src sub(reflexive G fr)).
 pose(price:=ArithmeticFusedReadFiringGrades.converted G M fr n fr ar h y w ArithmeticCapturedInnerReadCases.Beta _ mm choice ltac:(discriminate)edge).
 apply and_intro;[exact(and_left _ _ _ price)|].
 pose(fn:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ src))).
 pose(gr:=ArithmeticFusedBinderSelectedGrades.application_grades G Q N j(Succ n)C f a X U V ca av cb bv tr hc ha src).
 eapply(origin G Q K N F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr ar h y w _ rs loc fit normal src sub edge).
 intros J g more lookup value;rewrite ArithmeticFusedResidentBetaCallee.callee_ren.
 pose proof(more _ fn)as old;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in old.
 eapply(ArithmeticFusedResidentBetaCallee.selected J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(Oren g F)(rn g T)(rn g R)(rn g budget)(rn g v)(rr g r)
 (rn g n)(rn g k)(rn g C)(rn g D)(rn g u)(rn g f)(rn g U)(rn g V)(rn g(w 2))(rn g(w 3))(rn g ca)(rn g av)(rn g cb)(rn g bv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs)ltac:(lift more loc ArithmeticFusedOperandScene.scene_ren)old lookup value).
 lift more gr ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
End ArithmeticFusedResidentBetaFiring.
Print Assumptions ArithmeticFusedResidentBetaFiring.fired.
