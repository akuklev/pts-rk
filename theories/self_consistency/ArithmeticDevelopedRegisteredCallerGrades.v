(** Pay for the original operator's two formation grades from the actual
    domain and codomain typings in its caller's application rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedOperandClock ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationSortRanks
 ArithmeticProductEndpointTyping ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFusedSymbolicTargetWindow ArithmeticTypedSourceTransfer
 ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticRelativeArgumentPruning ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticNormalizedFacts ArithmeticGuardedPlateauDescent
 ArithmeticProjectedBinderWeakening ArithmeticFusedSymbolicReachedSort.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerProductClock ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticGreedyClassifierGrades.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerComponentGrades ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticDevelopedClassifierNormal ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypingNormality ArithmeticTypedSourceProductTyping ArithmeticTypingFunctionality ArithmeticFusedPathDeclarationRootProduct ArithmeticFusedComponentApplicationClock.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedDeclaredComponentGrades ArithmeticDevelopedRegisteredOperandClock
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedSymbolicRecursiveTyping ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampWitness.
Module ArithmeticDevelopedRegisteredCallerGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation src:=ArithmeticFusedPathDeclarationProductSource.fields. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key.
Local Abbreviation prior:=ArithmeticFusedOperandQuery.prior. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation tickrow:=ArithmeticFusedOperandStamp.row.
Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.

Local Abbreviation earlier:=ArithmeticDevelopedCallerComponentGrades.earlier.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation raw P op xs:=(fact(syntax_table P)(Succ(syntax_bound P))op xs).
Local Abbreviation cmp:=ArithmeticFusedPathDeclarationRootProduct.compare.
Local Abbreviation app:=(binary TApp).

Lemma from_components G Q K N F T R budget v r prev n k C D x U B a i b j raw0 script L H
 (res:sup G Q K N F T R budget v r)(prior:derives G(tickrow Q K N F v r prev))(fit:derives G(Le prev(ord Q)))
 (geo:derives G(scene Q F v r n k C D x))
 (domain:derives G(obs Q N prev(Succ n)C U(srt a)))(codomain:derives G(obs Q N prev(Succ(Succ n))(xt C U)B(srt b)))
 (na:derives G(num Q a i))(nb:derives G(num Q b j))
 (read0:derives G(row K n k x(pi U B)raw0 script(pi L H))):
 derives G(grades(dst F T R)n D L H a i b j).
Proof.
 eapply(ArithmeticCapturedPairedBinders.one G K false n k x(pi U B)U B raw0 script(pi L H)_
   (ArithmeticFusedPathDeclarationProductRanks.compact res)(eq_reflexivity _ _)read0).
 intros J f p more children;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose proof(and_left _ _ _ (and_right _ _ _ children))as ends;rewrite ArithmeticBinaryConstructors.binary_rename in ends.
 eapply(ArithmeticDevelopedDeclaredComponentGrades.grades_at_output J _ (rn f n)(rn f D)(p 5)(p 6)(rn f L)(rn f H)(rn f a)(rn f i)(rn f b)(rn f j)(symmetry _ _ _ ends)).
 eapply(ArithmeticDevelopedCallerComponentGrades.at_components J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f prev)(rn f n)(rn f k)(rn f C)(rn f D)(rn f x)(rn f U)(rn f B)(rn f a)(rn f i)(rn f b)(rn f j)(p 0)(p 1)(p 3)(p 5)(p 2)(p 4)(p 6)).
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 - lift more prior ArithmeticFusedOperandStamp.row_ren.
 - lift more geo ArithmeticFusedOperandScene.scene_ren.
 - exact(more _ fit).
 - pose proof(more _ domain)as dh;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename in dh;exact dh.
 - pose proof(more _ codomain)as ch;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in ch;exact ch.
 - lift more na ArithmeticWorkerBodyLabelledLambda.number_rename.
 - lift more nb ArithmeticWorkerBodyLabelledLambda.number_rename.
 - field children.
 - field children.
 - field children.
Qed.

Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Theorem at_predecessor G X K F T R budget v r prev n k E D u fn x C o B ca i cb j raw1 h1 fee raw0 script L H Y a ai b bi
 (Q:=ArithmeticSelectedStampWitness.obs X)(M:=dst F T R)
 (res:sup G Q K M F T R budget v r)(paid:derives G(tickrow Q K M F v r prev))(fit:derives G(Le prev(ord Q)))
 (place:derives G(scene Q F v r n k E D u))(caller:derives G(orig X(Succ n)E fn x C o))
 (trace:derives G(mix Q Q prev(Succ n)E fn x C(o 0)B ca i cb j raw1 h1 fee))
 (actual:derives G(row K n k u(pi(o 0)(o 1))raw0 script(pi L H)))(my:derives G(models Y))(grades0:derives G(grades Y n D L H a ai b bi)):
 derives G(And(Eq(o 3)ai)(Eq(o 5)bi)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res);pose(mq:=and_left _ _ _ cfg);pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(fn0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ trace))).
 assert(fn1:derives G(ty Q(Succ n)E fn(pi(o 0)(o 1))))by(field(and_left _ _ _ caller)).
 pose(eq:=ArithmeticTypingFunctionality.type_unique G _ _ _ _ _ _ _ _ _ (original_model _ _ mq)(normal_model _ _ mq)fn1 fn0).
 pose(ty_nf:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res fn0).
 pose(nn:=ArithmeticTypedSourceProductTyping.normal_children G M(Succ n)(o 0)B mm ty_nf).
 pose(st:=and_right _ _ _ (and_right _ _ _ trace));pose(dom:=ArithmeticFusedPathDeclarationApplicationSource.together _ _ _ _ _ _ _ _ (and_left _ _ _ st)(and_left _ _ _ nn)).
 pose(cod:=ArithmeticFusedPathDeclarationApplicationSource.together _ _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ st))(and_right _ _ _ nn)).
 assert(run:derives G(row K n k u(pi(o 0)B)raw0 script(pi L H)))by(apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ actual)];eqs|exact(and_right _ _ _ actual)]).
 assert(na:derives G(num Q ca i))by field st;assert(nb:derives G(num Q cb j))by field st.
 pose(out:=from_components G Q K M F T R budget v r prev n k E D u(o 0)B ca i cb j raw0 script L H res paid fit place dom cod na nb run).
 pose(exit0:=ArithmeticFusedPathDeclarationRootProduct.compare G M Y _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ mm)my out grades0).
 assert(old:derives G(grades Q(Succ n)E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by field(and_left _ _ _ caller).
 pose(old1:=ArithmeticDevelopedDeclaredComponentGrades.grades_at_output G Q(Succ n)E(o 0)(o 1)(o 0)B(o 2)(o 3)(o 4)(o 5)eq old).
 assert(current:derives G(grades Q(Succ n)E(o 0)B ca i cb j))by(apply and_intro;apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ dom))|exact na|exact(and_left _ _ _ (and_left _ _ _ cod))|exact nb]).
 pose(src0:=ArithmeticFusedPathDeclarationRootProduct.compare G Q Q _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ mq)(ArithmeticTypedSourceTransfer.joint _ _ mq)old1 current).
 apply and_intro;eapply transitivity;[exact(and_left _ _ _ src0)|exact(and_left _ _ _ exit0)|exact(and_right _ _ _ src0)|exact(and_right _ _ _ exit0)].
Qed.
Theorem at_parent G X K F T R budget v r tick n k E D u fn x C o raw0 script L H Y a i b j
 (Q:=ArithmeticSelectedStampWitness.obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v r)(paid:derives G(tickrow Q K M F v r tick))
 (fit:derives G(Le tick(ord Q)))(place:derives G(scene Q F v r n k E D u))(caller:derives G(orig X(Succ n)E fn x C o))
 (parent:derives G(obs Q Q tick(Succ n)E(app fn x)C))(actual:derives G(row K n k u(pi(o 0)(o 1))raw0 script(pi L H)))
 (my:derives G(models Y))(after:derives G(grades Y n D L H a i b j)):derives G(And(Eq(o 3)i)(Eq(o 5)j)).
Proof.
 eapply(ArithmeticDevelopedRegisteredOperandClock.at_observer G Q Q K F T R budget v r tick(Succ n)E fn x C(o 0)_ res paid fit
   (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res))parent ltac:(field(and_left _ _ _ caller))).
 intros J f pred B ca av cb bv x1 h1 fee more age small receipt mixed;cbn[rename_formula].
 eapply(at_predecessor J(rx f X)(rename_parameters f K)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)pred(rn f n)(rn f k)(rn f E)(rn f D)
  (rn f u)(rn f fn)(rn f x)(rn f C)(rr f o)B ca av cb bv x1 h1 fee(rn f raw0)(rn f script)(rn f L)(rn f H)(rename_parameters f Y)(rn f a)(rn f i)(rn f b)(rn f j)
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)receipt small ltac:(lift more place ArithmeticFusedOperandScene.scene_ren)
  ltac:(lift more caller ArithmeticOriginalApplicationOccurrences.origin_ren)mixed).
 - pose proof(more _ actual)as row0;rewrite ArithmeticCapturedBinderRows.row_ren,!ArithmeticBinaryConstructors.binary_rename in row0;exact row0.
 - lift more my ArithmeticTypedSourceTransfer.models_rename.
 - lift more after ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
End ArithmeticDevelopedRegisteredCallerGrades.
Print Assumptions ArithmeticDevelopedRegisteredCallerGrades.at_parent.
