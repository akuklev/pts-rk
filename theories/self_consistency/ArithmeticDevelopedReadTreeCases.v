(** Invert the actual typing clause. Only an application with a lambda
    replacement can require a new physical normalization history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedReadTreeClock
 ArithmeticDevelopedTypingClockOffset ArithmeticDevelopedTypingReadClock ArithmeticDevelopedCompactPackage ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticWorkerBodyLabelledLambda
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticTypingRowDescent ArithmeticDevelopedTypingBinderSuccessor ArithmeticDevelopedReadTreeLeaves ArithmeticTypedHeadCases ArithmeticFusedOperandBranches ArithmeticBinderSkeletonGrammar ArithmeticScopeConstructors
 ArithmeticDevelopedReadTreeBinder ArithmeticDevelopedReadTreeShift ArithmeticDevelopedBinderDomainNumber ArithmeticReadbackSortGrade ArithmeticDomainSyntax ArithmeticDevelopedBinderPredecessor ArithmeticHereditaryNormalSyntax ArithmeticGuardedPlateauSource ArithmeticFusedOperandClock ArithmeticFusedZeroHead
 ArithmeticFusedPathDeclarationProductSource ArithmeticDevelopedDeclaredComponentGrades ArithmeticFactTransport
 ArithmeticRankStampNodes ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetRoot ArithmeticSourceModelWitnesses
 ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticCallBounds ArithmeticArgumentPruning.
Module ArithmeticDevelopedReadTreeCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rec:=ArithmeticDevelopedReadTreeNodes.record. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation cash:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base.
Local Abbreviation raw K u ur:=(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;u;ur]).
Local Abbreviation opn:=ArithmeticCapturedBinderRead.node. Local Abbreviation binder:=ArithmeticCapturedBinderRead.binder.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation tick:=ArithmeticDevelopedReadTreeClock.line.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation sort:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Opaque iterate.
Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs.
Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation app:=(binary TApp). Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation leaf:=ArithmeticBinderSkeletonGrammar.leaf_tag.
Lemma reindex G K v n k u a t (eq:derives G(Eq a t))(rd:derives G(result true K v n k u a)):
 derives G(result true K v n k u t).
Proof.
 pose proof(eq_subst G a t(result true(rm S K)(shift_term v)(shift_term n)(shift_term k)(shift_term u)(Var 0)))as h.
 unfold inst in h;rewrite !ArithmeticDevelopedReadTreeWitness.result_sub,!parameters_inst,!instantiate_shift_term in h;exact(h eq rd).
Qed.
Lemma move_input G Q M F v r limit j n k E D u t W J f a
 (more:mv G J f)(point:derives G(input Q M F v r limit j n k E D u t W))(shape:derives J(Eq(rn f t)a)):
 derives J(input(rm f Q)(rm f M)(rf f F)(rn f v)(rr f r)(rn f limit)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)a(rn f W)).
Proof.
 apply and_intro;[lift more (and_left _ _ _ point) ArithmeticFusedOperandScene.scene_ren|].
 pose(rest:=and_right _ _ _ point);apply and_intro;[exact(more _ (and_left _ _ _ rest))|].
 pose(age:=and_right _ _ _ rest);apply and_intro;[exact(more _ (and_left _ _ _ age))|].
 eapply ArithmeticFusedOperandBranches.change;[exact shape|apply eq_reflexivity|lift more (and_right _ _ _ age) ArithmeticFusedPathDeclarationApplicationSource.observed_ren].
Qed.
Theorem dispatch G Q K F T R budget v r j n k E D u t W (M:=dst F T R)
 (res:sup G Q K M F T R budget v r)(paid:derives G(cash v K))(clock:derives G(stamp Q K M F v r(low Q)))
 (previous:derives G(tick Q K M F v r(cap Q)j))(root:derives G(ty Q(r 0)(r 1)(r 2)(r 3)))
 (point:derives G(input Q M F v r(cap Q)(Succ j)n k E D u t W))
 (application:forall J f a b,mv G J f->derives J(Eq(rn f t)(app a b))->derives J(lambda(rn f u))->
  derives J(input(rm f Q)(rm f M)(rf f F)(rn f v)(rr f r)(cap(rm f Q))(Succ(rn f j))(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(app a b)(rn f W))->
  derives J(result true(rm f K)(rn f v)(rn f n)(rn f k)(rn f u)(app a b))):
 derives G(result true K v n k u t).
Proof.
 pose(seen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ point))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ seen)).
 eapply(ArithmeticTypedHeadCases.cases G Q(Succ n)E t W _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))typed).
 - intros J f var a more shape;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
   eapply reindex;[apply symmetry;exact shape|].
   pose(rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
   pose proof(move_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ more point shape)as i;rewrite ArithmeticDevelopedTypingClockOffset.cap_ren in i.
   exact(ArithmeticDevelopedReadTreeLeaves.at_leaf J (rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(Succ(rn f j))(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)var a(rn f W)rs ltac:(lift more paid ArithmeticDevelopedCompactPackage.funded_ren)i).
 - intros J f kind a b more shape;rewrite ArithmeticDevelopedReadTreeWitness.result_ren.
   eapply reindex;[apply symmetry;exact shape|].
   pose(rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
   pose proof(more _ paid)as money;rewrite ArithmeticDevelopedCompactPackage.funded_ren in money.
   pose proof(more _ clock)as sorts;rewrite ArithmeticFusedOperandStamp.row_ren in sorts.
   pose proof(more _ previous)as prev;rewrite ArithmeticDevelopedReadTreeClock.line_ren,ArithmeticDevelopedTypingClockOffset.cap_ren in prev.
   pose proof(more _ root)as seed;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in seed.
   pose proof(move_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ more point shape)as i;rewrite ArithmeticDevelopedTypingClockOffset.cap_ren in i.
   destruct kind.
   + exact(ArithmeticDevelopedTypingBinderSuccessor.at_binder J false (rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)a b(rn f W) rs money sorts prev seed i).
   + exact(ArithmeticDevelopedTypingBinderSuccessor.at_binder J true (rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)a b(rn f W) rs money sorts prev seed i).
   + eapply or_elim;[exact(classical J(lambda(rn f u)))| |].
     * apply(application _ f a b);[intros B h;apply under,more;exact h|apply under;exact shape|apply here|apply under;exact i].
     * eapply(ArithmeticDevelopedReadTreeLeaves.fixed _ (rm f Q)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(Succ(rn f j))(rn f n)(rn f k)(rn f E)(rn f D)(rn f u)(app a b)(rn f W)
          (ArithmeticFusedOperandBranches.under_resources _ _ _ _ _ _ _ _ _ _ _ rs)(under _ _ _ money)(under _ _ _ i)).
       right;apply here.
Qed.
End ArithmeticDevelopedReadTreeCases.
Print Assumptions ArithmeticDevelopedReadTreeCases.dispatch.
