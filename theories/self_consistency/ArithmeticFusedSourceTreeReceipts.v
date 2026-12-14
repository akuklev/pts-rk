(** Read the actual greedy endpoint of an application-free source in the
    designated checker, including its original substitution certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticNormalizedProgram ArithmeticFactTransport
 ArithmeticBinderSkeletonCertified ArithmeticCapturedBinderRows ArithmeticFusedBinderClassifierRows ArithmeticFusedCalleeReadNormal
 ArithmeticFusedSourceTreeFormation ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedOperandDigitBudget
 ArithmeticSourceBinderOffsets ArithmeticFusedCompactVariableOrigin ArithmeticRankStampNodes ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticNeutralClassifierReadback ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticBinaryConstructors.
Module ArithmeticFusedSourceTreeReceipts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation bound:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation budget:=ArithmeticFusedPathDeclarationAllocation.budget.
Local Abbreviation receipt M n u t out:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)n u t out).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Definition result M n u t out:=And(nf M n out)(receipt M n u t out).
Lemma result_ren M n u t out f:rename_formula f(result M n u t out)=result(rename_parameters f M)(rn f n)(rn f u)(rn f t)(rn f out).
Proof. unfold result;cbn[rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticNeutralClassifierReadback.receipt_ren;reflexivity. Qed.

Lemma observed G K M v n u t x h p L j out (mk:derives G(conditions K))(mm:derives G(conditions M))
 (cap:derives G(bound K(iterate 1135 v)))(bs:derives G(Le(iterate 3590 v)(syntax_bound M)))(bn:derives G(Le(iterate 3590 v)(normal_bound M)))
 (nn:derives G(Le n v))(rd:derives G(row K n Zero u t x h x))(mf:derives G(frame p))(hist:derives G(next p n t u L j out)):
 derives G(result M n u t out).
Proof.
 pose(kx:=and_left _ _ _ cap). pose(kn:=and_right _ _ _ cap).
 pose(limit:=height_monotone 1135 3590 ltac:(lia) G v).
 assert(incl:derives G(ArithmeticTypedSourceTransfer.includes K M)).
 { apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mk|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mm|apply and_intro]];
   eapply transitive;[exact kx|eapply transitive;[exact limit|exact bs]|exact kn|eapply transitive;[exact limit|exact bn]]. }
 pose(read:=and_right _ _ _ rd).
 pose(xx:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 read)kn).
 assert(normal:derives G(nf M n x)).
 { eapply(ArithmeticFusedCalleeReadNormal.from_read G K M(iterate 1135 v)n x h x mk mm);[| |eapply transitive;[exact nn|apply increasing]|exact xx|exact read].
   all:rewrite <-iterate_add;eapply transitive with(t:=iterate 3590 v);[apply height_monotone;lia|assumption]. }
 pose(same:=symmetry _ _ _ (ArithmeticFusedSourceTreeFormation.pin G K M p n t u x h L j out mk mm mf rd normal hist)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact normal];eqs|].
 eapply(ArithmeticNeutralClassifierReadback.close G _ _ _ _ n u t out x h).
 - exact(ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ incl(and_left _ _ _ rd)).
 - eapply ArithmeticFactTransport.transport;[|exact(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ incl read)];eqs.
Qed.

Theorem at_source G Q M v n D u A t C p L j out
 (rs:derives G(budget Q M v))(arg:derives G(typed Q n D u A))(old:derives G(typed Q(Succ n)(xt D A)t C))
 (tree:derives G(pure(normal_bound Q)t))(mf:derives G(frame p))(hist:derives G(next p n t u L j out)):derives G(result M n u t out).
Proof.
 pose(mq:=and_left _ _ _ rs). pose(mm:=and_left _ _ _ (and_right _ _ _ rs)).
 pose(bounds:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rs))). pose(pay:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rs))).
 pose(small:=and_right _ _ _ bounds). pose(n0:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0(and_left _ _ _ arg))small).
 pose(u0:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ arg))small).
 pose(tb:=ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ old)).
 eapply(ArithmeticFusedOperandDigitBudget.choose G v _);intros J f K m mk cap bs bn.
 pose(mp:=ltac:(lift m mq conditions_rename):derives J(conditions(rename_parameters f Q))).
 pose(price:=height_monotone 306 1077 ltac:(lia)J(rn f v)).
 eapply(ArithmeticFusedBinderClassifierRows.fixed J K(rename_parameters f Q)(rename_parameters f Q)(rn f(normal_bound Q))(rn f v)(rn f n)Zero(rn f u)(rn f t)_ mk mp mp
 ltac:(lift m (and_right _ _ _ arg) ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m (and_right _ _ _ old) ArithmeticHereditaryNormalSyntax.normal_rename)
 (m _ tb)ltac:(lift m tree ArithmeticBinderSkeletonCertified.pure_rename)(zero _ _)(m _ n0)(m _ u0)(m _ (transitive _ _ _ _ tb small))
 (transitive _ _ _ _ price bs)(transitive _ _ _ _ price bn)).
 intros H g x h more row0;rewrite ArithmeticDomainSyntax.ArithmeticDomainSyntax.rename_formula_comp,result_ren.
 pose(full:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(both _ pay)as paid;cbn[rename_formula]in paid;rewrite iterate_rename in paid.
 pose proof(more _ cap)as limit;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename,rename_term_comp in limit.
 repeat rewrite rename_term_comp in row0.
 exact(observed H(rename_parameters g K)(rename_parameters full M)(rn full v)(rn full n)(rn full u)(rn full t)x h(rr full p)(rn full L)(rn full j)(rn full out)
 ltac:(lift more mk conditions_rename)ltac:(lift both mm conditions_rename)limit(and_left _ _ _ paid)(and_right _ _ _ paid)(both _ n0)row0
 ltac:(lift both mf ArithmeticParallelPassObservation.frame_rename)ltac:(lift both hist ArithmeticTypedSourceParallelContractum.next_rename)).
Qed.
End ArithmeticFusedSourceTreeReceipts.
Print Assumptions ArithmeticFusedSourceTreeReceipts.at_source.
