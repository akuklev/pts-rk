(** Supply the two formation grades at an actual signed application whose
    product domain calls the selected variable on another variable and
    whose observed tail strictly dominates the domain successor. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticFusedComponentApplicationClock ArithmeticFusedSpineComponentRows ArithmeticFusedExposedVariableGrade ArithmeticFusedSpineVariableDomain
 ArithmeticFusedSelectedProductFrame ArithmeticFusedSelectedTypedMark ArithmeticRankStampWitness ArithmeticRankedRedexProgram ArithmeticTypedProductGrades
 ArithmeticFusedOccurrenceCopyInterface ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedSpineProductFormation ArithmeticFusedSpineRigidFormation ArithmeticFusedMarkedCalleeGrades ArithmeticGreedyClassifierGrades
 ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticTypingRowDescent ArithmeticCallSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticMaximumFunctionality ArithmeticSourceModelWitnesses ArithmeticSelectedLambdaComparison
 ArithmeticTypedSourceTransfer.
Module ArithmeticFusedObservedVariableGrade.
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

Lemma owner_ren X table n D u T mark k A t B ca i cb j w al bl h g:rename_formula g(own X table n D u T mark k A t B ca i cb j w al bl h)=
 own(ren g X)(rn g table)(rn g n)(rn g D)(rn g u)(rn g T)(rn g mark)(rn g k)(rn g A)(rn g t)(rn g B)(rn g ca)(rn g i)(rn g cb)(rn g j)
  (rn g w)(rn g al)(rn g bl)(rn g h).
Proof. unfold own,ArithmeticRankStampWitness.entry;cbn[rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename,
 ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticTypedProductGrades.bounds_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,
 ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticRankedRedexProgram.fact_rename,
 ArithmeticFusedOccurrenceCopyInterface.reading_ren,!ArithmeticBinaryConstructors.binary_rename.
 unfold ArithmeticRankedRedexProgram.binder_stamp;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.

Theorem component_price G X M v j n D u T table mark k A t B ca i cb l w al bl ht name arg x h F d dv c cv
 (Q:=src X)(mq:derives G(conditions Q))(mm:derives G(conditions M))(space:derives G(covers M Q))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 3413 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (sign:derives G(own X table n D u T mark k A t B ca i cb l w al bl ht))(root:derives G(ty Q n D u T))
 (idx:derives G(num Q name Zero))(fit:derives G(Le j(low Q)))(r:derives G(component Q M j n(xt D T)D Zero u(app(var name)(var arg))x h F d dv c cv)):
 derives G(And(Eq d c)(Eq dv cv)).
Proof.
 pose(before:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r))).
 pose(after:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r))).
 eapply(ArithmeticFusedComponentApplicationClock.application G Q M j n(xt D T)D Zero u(app(var name)(var arg))x h F d dv c cv(var name)(var arg)_ mq mm fit r(eq_reflexivity _ _)).
 intros J g p U V a av b bv s hs scr fr ar m _ mix shape sf sa rd;cbn[rename_formula].
 pose proof(m _ idx)as index;unfold num in index;rewrite fact_rename in index.
 pose proof(m _ before)as num0;unfold num in num0;rewrite fact_rename in num0.
 rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in mix.
 rewrite ArithmeticArgumentPruning.unary_rename in sf,sa.
 exact(ArithmeticFusedExposedVariableGrade.price J(ren g X)(rename_parameters g M)(rename_parameters g M)(rn g v)p(rn g n)(rn g D)(rn g u)(rn g T)(rn g table)(rn g mark)(rn g k)
   (rn g A)(rn g t)(rn g B)(rn g ca)(rn g i)(rn g cb)(rn g l)(rn g w)(rn g al)(rn g bl)(rn g ht)(rn g name)(rn g arg)U V a av b bv s hs scr(rn g x)(rn g h)(rn g F)
   (rn g d)(rn g dv)(rn g c)(rn g cv)ar fr ltac:(lift m mq conditions_rename)ltac:(lift m mm conditions_rename)ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren)
   (m _ cs)(m _ cn)ltac:(size_up m bs)ltac:(size_up m bn)ltac:(lift m sign owner_ren)
   ltac:(lift m root ArithmeticTypedEnvironmentSyntax.typing_rename)mix index sf sa shape rd num0 ltac:(lift m after ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
Qed.

Lemma original_sort G Q M j n C D k u t x h F d dv c cv (r:derives G(component Q M j n C D k u t x h F d dv c cv)):derives G(sorted Q(Succ n)C t d dv).
Proof. apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ r)))|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ r)))]. Qed.

Theorem at_product G X M v n D f u L H o name arg V c p d q table A t B ca i cb l w al bl ht
 (Q:=src X)(mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M Q))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 3413 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (root:derives G(orig X n D f u(pi L H)o))(shape:derives G(Eq(o 1)(pi(app(var name)(var arg))V)))(after:derives G(grades Q n D L H c p d q))
 (sign:derives G(own X table n D u(o 0)(o 12)(o 3)A t B ca i cb l w al bl ht))(idx:derives G(num Q name Zero))
 (strict:derives G(Le(Succ(Succ p))(o 5))):derives G(grades M(Succ n)(xt D(o 0))(app(var name)(var arg))V c p d q).
Proof.
 pose(mq:=and_left _ _ _ mx). pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source _ _ _ mq mm space).
 pose(total:=ArithmeticFusedSpineRigidFormation.maximum G X n D f u L H o c p d q mx root after).
 pose(out:=ArithmeticFusedSpineVariableDomain.dominant _ _ _ _ total strict).
 assert(parent:derives G(ty Q n D u(o 0)))by field (and_left _ _ _ (and_right _ _ _ root)).
 eapply(ArithmeticFusedSpineComponentRows.at_call G X M n D f u L H o(app(var name)(var arg))V c p d q _ mx mm space root shape after).
 intros J g a av b bv ur ar br dh dk m max0 _ left right.
 rewrite ArithmeticRankedLookupInterfaces.grades_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in left.
 rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in right.
 pose(P:=rename_parameters g Q);pose(Y:=rename_parameters g M). pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions P)).
 pose(ym:=ltac:(lift m mm conditions_rename):derives J(conditions Y)).
 pose proof(m _ idx)as name0;unfold num in name0;rewrite fact_rename in name0.
 pose(z:=component_price J(ren g X)Y(rn g v)(normal_bound P)(rn g n)(rn g D)(rn g u)(rn g(o 0))(rn g table)(rn g(o 12))(rn g(o 3))(rn g A)(rn g t)(rn g B)
   (rn g ca)(rn g i)(rn g cb)(rn g l)(rn g w)(rn g al)(rn g bl)(rn g ht)(rn g name)(rn g arg)ar dh(rn g L)a av(rn g c)(rn g p)cfg ym
   ltac:(lift m space ArithmeticFusedSpineProductFormation.covers_ren)(m _ cs)(m _ cn)ltac:(size_up m bs)ltac:(size_up m bn)
   ltac:(lift m sign owner_ren)ltac:(lift m parent ArithmeticTypedEnvironmentSyntax.typing_rename)
   name0(successor_right _ _ _ (reflexive _ _))left).
 pose(ep:=and_right _ _ _ z).
 assert(hi:derives J(Le(Succ(Succ av))(rn g(o 5))))by(eapply left_equality;[apply successor,successor,symmetry;exact ep|exact(m _ strict)]).
 pose(max1:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ cfg)max0).
 pose(eq0:=ArithmeticFusedSpineVariableDomain.dominant _ _ _ _ max1 hi).
 pose(inc1:=ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename):derives J(ArithmeticTypedSourceTransfer.includes P Y)).
 pose proof(m _ after)as seen;rewrite ArithmeticRankedLookupInterfaces.grades_ren in seen.
 pose(l0:=original_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ left).
 pose(r0:=original_sort _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ right).
 apply and_intro;eapply ArithmeticFusedMarkedCalleeGrades.identify_sort;[exact cfg|exact ym|exact(and_left _ _ _ seen)|
   exact(ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ inc1 l0)|apply symmetry;exact ep|
   exact cfg|exact ym|exact(and_right _ _ _ seen)|exact(ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ inc1 r0)|
   eapply transitivity;[apply symmetry;exact(m _ out)|exact eq0]].
Qed.
End ArithmeticFusedObservedVariableGrade.
Print Assumptions ArithmeticFusedObservedVariableGrade.component_price.
Print Assumptions ArithmeticFusedObservedVariableGrade.at_product.
