(** The lifted variable codomain and the original application domain
    recover both formation grades even when the maximum is tied. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticFusedObservedVariableGrade ArithmeticFusedLiftedVariableSort ArithmeticNaturalFunctionality ArithmeticCapturedBinderRows ArithmeticFusedComponentApplicationClock ArithmeticFusedSpineComponentRows ArithmeticFusedExposedVariableGrade ArithmeticFusedSpineVariableDomain
 ArithmeticFusedSelectedProductFrame ArithmeticFusedSelectedTypedMark ArithmeticRankStampWitness ArithmeticRankedRedexProgram ArithmeticTypedProductGrades
 ArithmeticFusedOccurrenceCopyInterface ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedSpineProductFormation ArithmeticFusedSpineRigidFormation ArithmeticFusedMarkedCalleeGrades ArithmeticGreedyClassifierGrades
 ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticTypingRowDescent ArithmeticCallSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticMaximumFunctionality ArithmeticSourceModelWitnesses ArithmeticSelectedLambdaComparison
 ArithmeticTypedSourceTransfer.
Module ArithmeticFusedVariableTailFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation xt:=(binary GExtend). Local Abbreviation var:=(unary TVar).
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation own:=ArithmeticFusedSelectedProductFrame.functional.
Local Abbreviation src:=ArithmeticSelectedStampWitness.obs. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation component:=ArithmeticFusedSpineComponentRows.component. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Ltac size_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.

Lemma tail_grade G Q M j n D T U L u dr dh raised name ar h H b bv d dv A B
 (mq:derives G(conditions Q))(par:derives G(Eq T(pi A B)))(domain:derives G(ArithmeticCapturedBinderRows.row Q n Zero u U dr dh L))
 (tail:derives G(component Q M j(Succ n)(xt(xt D T)U)(xt D L)(Succ Zero)raised(var name)ar h H b bv d dv)):
 derives G(Eq bv dv).
Proof.
 pose(seen:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ tail))).
 pose(e:=ArithmeticFusedLiftedVariableSort.compare G Q n D T U L u dr dh raised name ar h H b d A B mq par domain
   (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ tail)))(and_left _ _ _ seen)(and_left _ _ _ (and_right _ _ _ tail))).
 eapply ArithmeticNaturalFunctionality.natural_unique;[exact(original_model _ _ mq)|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tail)))|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ seen)];split;[apply symmetry;exact e|split;[apply eq_reflexivity|exact tt]].
Qed.

Theorem at_product G X M v n D f u L H o name arg tail c p d q table A t B ca i cb l w al bl ht
 (Q:=src X)(mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M Q))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 3413 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (root:derives G(orig X n D f u(pi L H)o))(shape:derives G(Eq(o 1)(pi(app(var name)(var arg))(var tail))))(after:derives G(grades Q n D L H c p d q))
 (sign:derives G(own X table n D u(o 0)(o 12)(o 3)A t B ca i cb l w al bl ht))(idx:derives G(num Q name Zero))
:derives G(grades M(Succ n)(xt D(o 0))(app(var name)(var arg))(var tail)c p d q).
Proof.
 pose(mq:=and_left _ _ _ mx). pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source _ _ _ mq mm space).
 assert(parent:derives G(ty Q n D u(o 0)))by field (and_left _ _ _ (and_right _ _ _ root)).
 eapply(ArithmeticFusedSpineComponentRows.at_call G X M n D f u L H o(app(var name)(var arg))(var tail)c p d q _ mx mm space root shape after).
 intros J g a av b bv ur ar br dh dk m max0 _ left right.
 rewrite ArithmeticRankedLookupInterfaces.grades_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in left.
 rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in right.
 pose(P:=rename_parameters g Q);pose(Y:=rename_parameters g M). pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions P)).
 pose(ym:=ltac:(lift m mm conditions_rename):derives J(conditions Y)).
 pose proof(m _ idx)as name0;unfold num in name0;rewrite fact_rename in name0.
 pose(z:=ArithmeticFusedObservedVariableGrade.component_price J(ren g X)Y(rn g v)(normal_bound P)(rn g n)(rn g D)(rn g u)(rn g(o 0))(rn g table)(rn g(o 12))(rn g(o 3))(rn g A)(rn g t)(rn g B)
   (rn g ca)(rn g i)(rn g cb)(rn g l)(rn g w)(rn g al)(rn g bl)(rn g ht)(rn g name)(rn g arg)ar dh(rn g L)a av(rn g c)(rn g p)cfg ym
   ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren)(m _ cs)(m _ cn)ltac:(size_up m bs)ltac:(size_up m bn)
   ltac:(lift m sign ArithmeticFusedObservedVariableGrade.owner_ren)ltac:(lift m parent ArithmeticTypedEnvironmentSyntax.typing_rename)
   name0(successor_right _ _ _ (reflexive _ _))left).
 pose(ep:=and_right _ _ _ z).
 pose proof(m _ (and_left _ _ _ (and_right _ _ _ sign)))as par;cbn[rename_formula]in par;rewrite ArithmeticBinaryConstructors.binary_rename in par.
 pose(eq0:=tail_grade J P Y(normal_bound P)(rn g n)(rn g D)(rn g(o 0))(app(var(rn g name))(var(rn g arg)))(rn g L)(rn g u)ar dh ur(rn g tail)br dk(rn g H)
   b bv(rn g d)(rn g q)(rn g A)(rn g B)cfg par(and_left _ _ _ (and_right _ _ _ left))right).
 pose(inc1:=ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename):derives J(ArithmeticTypedSourceTransfer.includes P Y)).
 pose proof(m _ after)as seen;rewrite ArithmeticRankedLookupInterfaces.grades_ren in seen.
 pose(l0:=ArithmeticFusedObservedVariableGrade.original_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left).
 pose(r0:=ArithmeticFusedObservedVariableGrade.original_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ right).
 apply and_intro;eapply ArithmeticFusedMarkedCalleeGrades.identify_sort;[exact cfg|exact ym|exact(and_left _ _ _ seen)|
   exact(ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ inc1 l0)|apply symmetry;exact ep|
   exact cfg|exact ym|exact(and_right _ _ _ seen)|exact(ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ inc1 r0)|
   apply symmetry;exact eq0].
Qed.
End ArithmeticFusedVariableTailFormation.
Print Assumptions ArithmeticFusedVariableTailFormation.at_product.
