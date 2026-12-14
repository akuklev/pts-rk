(** Initialize the fixed offset family directly from an original source
    operand and its classifier. The family is shared by every binder of
    the source tree. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetSite ArithmeticProjectedSortedLookup
 ArithmeticProjectedBinderBudget ArithmeticSourceBinderOffsets ArithmeticOffsetOutputObserver ArithmeticFusedPathDeclarationAllocation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticTypedSourceTransfer ArithmeticProjectedBinderOffsets
 ArithmeticNormalizedProgram ArithmeticCapturedBetaEndpoint ArithmeticFusedFutureTypedBinder ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticTypingOffsetParameters
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedOperandDigitBudget ArithmeticFusedPathDeclarationProductWindow ArithmeticBinaryConstructors.
Module ArithmeticFusedSourceTreeSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation budget:=ArithmeticFusedPathDeclarationAllocation.budget.
Local Abbreviation res:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation input:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation xt:=(binary GExtend).
Local Opaque iterate.

Definition slots n D u A g i (k:nat):=nth k[n;D;u;A;Zero;Zero;Zero;g;i]Zero.
Definition output G Q Z v n D u A g i X:=
 forall J f F T R K,mv G J f->let M:=dst F T R in let r:=slots(rn f n)(rn f D)(rn f u)(rn f A)(rn f g)(rn f i) in
 res J(rename_parameters f Q)K(rename_parameters f Q)F T R(wide(rn f v))(rn f v)r->
 derives J(point(rename_parameters f Q)F r(rn f n)Zero(xt(rn f D)(rn f A))(rn f D)(rn f u)(rn f A))->
 derives J(conditions M)->derives J(inc M(rename_parameters f Z))->
 derives J(Le(iterate 1077(rn f v))(syntax_bound K))->derives J(Le(iterate 1077(rn f v))(normal_bound K))->derives J(rename_formula f X).

Lemma tables G Q Z F T R K v n D u A g i (M:=dst F T R)(r:=slots n D u A g i)
 (paid:derives G(budget Q Z v))(root:derives G(input Q n D u A g i))
 (init:derives G(ArithmeticSourceBinderOffsets.started F Q Z(wide v)n D u A g i))(mm:derives G(conditions M))
 (mk:derives G(conditions K))(bounds:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds K(iterate 1135 v))):
 (res G Q K Q F T R(wide v)v r * derives G(point Q F r n Zero(xt D A)D u A) * derives G(inc M Z))%type.
Proof.
 pose(limits:=ArithmeticFusedPathDeclarationAllocation.large _ _ _ _ paid).
 pose(mq:=and_left _ _ _ paid). pose(alloc:=and_left _ _ _ init).
 pose(caps:=ArithmeticFusedSymbolicOffsetRoot.caps G Q Z F T R(wide v)limits alloc mm).
 pose(up:=and_left _ _ _ caps).
 assert(cfg:derives G(ArithmeticFusedSymbolicOffsetSite.config Q F T R(wide v)r)).
 { apply and_intro;[exact mq|apply and_intro;[exact mm|apply and_intro;[exact alloc|apply and_intro;[field limits|apply and_intro;[field limits|field init]]]]]. }
 assert(rs:res G Q K Q F T R(wide v)v r).
 { constructor;[exact cfg|exact up|exact(ArithmeticFusedPathDeclarationAllocation.reserve _ F T R v alloc)|field paid|exact mk| |exact mq|apply height_monotone;lia].
   apply and_intro;eapply transitive;[exact(and_left _ _ _ bounds)|apply height_monotone;lia|exact(and_right _ _ _ bounds)|apply height_monotone;lia]. }
 split;[split;[exact rs|]|field init].
 apply and_intro;[field init|apply and_intro].
 - eapply ArithmeticProjectedSortedLookup.initial;[exact alloc|exact mq|field limits].
 - apply and_intro;[eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing _ up);exact(and_left _ _ _ (and_left _ _ _ root))|
   eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal _ up);exact(and_right _ _ _ (and_left _ _ _ root))].
Qed.

Theorem supply G Q Z v n D u A g i X (paid:derives G(budget Q Z v))(root:derives G(input Q n D u A g i))
 (go:output G Q Z v n D u A g i X):derives G X.
Proof.
 eapply(ArithmeticSourceBinderOffsets.supply G Q Z(wide v)n D u A g i (ArithmeticFusedPathDeclarationAllocation.large _ _ _ _ paid)root X).
 intros J f F m init.
 pose(alloc:=and_left _ _ _ init).
 eapply(ArithmeticOffsetOutputObserver.observe J F(rn f(wide v))_ alloc).
 intros L h T R more mm.
 eapply(ArithmeticFusedOperandDigitBudget.choose L(rn h(rn f v))_).
 intros H l K last mk cap bs bn.
 pose(hl:=fun j=>l(h j)). pose(full:=fun j=>l(h(f j))).
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more last).
 pose(stages:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m both).
 pose(F1:=ArithmeticTypingOffsetParameters.rename_parameters hl F).
 pose proof(both _ init)as init1;unfold ArithmeticSourceBinderOffsets.started in init1;cbn[rename_formula]in init1;
 rewrite ArithmeticProjectedBinderBudget.allocation_ren,!ArithmeticTypedSourceTransfer.includes_rename,ArithmeticProjectedBinderOffsets.origin_ren,
 ArithmeticProjectedBinderOffsets.value_ren,!ArithmeticCapturedBetaEndpoint.ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp,ArithmeticFusedPathDeclarationAllocation.wide_ren in init1.
 pose proof(last _ mm)as mm1;rewrite conditions_rename in mm1.
 assert(model:derives H(conditions(dst F1(rn l T)(rn l R)))).
 { change (derives H(conditions(dst (ArithmeticTypingOffsetParameters.rename_parameters l (ArithmeticTypingOffsetParameters.rename_parameters h F))(rn l T)(rn l R)))) in mm1.
   rewrite ArithmeticFusedFutureTypedBinder.prefix_comp in mm1;exact mm1. }
 rewrite !rename_term_comp in cap,bs,bn.
 destruct(tables H(rename_parameters full Q)(rename_parameters full Z)F1(rn l T)(rn l R)K(rn full v)(rn full n)(rn full D)(rn full u)(rn full A)(rn full g)(rn full i)
 ltac:(lift stages paid ArithmeticFusedPathDeclarationAllocation.budget_ren)ltac:(lift stages root ArithmeticSourceBinderOffsets.input_ren)init1 model mk cap)as [[rs pt]out].
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 exact(go H full F1(rn l T)(rn l R)K stages rs pt model out bs bn).
Qed.
End ArithmeticFusedSourceTreeSetup.
Print Assumptions ArithmeticFusedSourceTreeSetup.supply.
