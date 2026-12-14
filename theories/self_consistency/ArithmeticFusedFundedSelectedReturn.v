(** Recover both prices at the selected signed frame inside the original funded destination, starting from the compact parent typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticSelectedVariableClassifier ArithmeticLookupFunctionality ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedPathDeclarationRootProduct
 ArithmeticFusedPathDeclarationSelectedProduct ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedRetainedSelectedDomain ArithmeticFusedMarkedCallerReturn ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedClassifierNormal ArithmeticGreedyClassifierGrades ArithmeticRankStampGrade
 ArithmeticFusedSortGradeInduction ArithmeticFusedSelectedResultCaptured ArithmeticFusedSpineDependentFormation ArithmeticFusedSelectedProductFrame
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedSelectedOneProduct ArithmeticParallelPassBounds ArithmeticTypingOffsetParameters
 ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses ArithmeticFusedSelectedDependentReturn ArithmeticFusedCompactDependentFormation ArithmeticFusedCompactSpineChild
 ArithmeticFusedZeroHead ArithmeticFusedCompactVariableOrigin ArithmeticFusedSymbolicCapturedFrontier ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedSymbolicSite.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedFundedSelectedReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation raw M op vs:=(fact(syntax_table M)(Succ(syntax_bound M))op vs). Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation recpt:=ArithmeticFusedPathDeclarationProductReceipt.receipt. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation held0:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.

Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Theorem selected_using G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o Y ca i cb j
 (X:=ArithmeticSelectedStampWitness.Settings(dst F T Z)PS R W M0)
 (M:=obs X)
 (held:held0 G Q F T Z(wide v)v r p q root s D C)(hit:derives G(point Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (shape:derives G(Eq V0(pi A(pi B E))))(mx:derives G(ready X))
 (outer:derives G(orig X(Succ(s 0))(s 1)(app(var name)a)x T1 parent))
 (inner:derives G(orig X(Succ(s 0))(s 1)(var name)a(pi(parent 0)(parent 1))o))
 (idx:derives G(num(obs X)name(s 2)))(my:derives G(models Y))(target:derives G(grades Y(Succ(s 0))(xt D A)B E ca i cb j))
 (small:derives G(typed Q(Succ(s 0))(s 1)(app(var name)a)(pi(parent 0)(parent 1))))(ih:ArithmeticDevelopedLowerSortReturn.witness G M(r 8)):
 derives G(And(Eq(parent 3)i)(Eq(parent 5)j)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationHead.ready held).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(inc:=ArithmeticFusedPathDeclarationSourcePrefix.includes _ _ mf).
 pose(start:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))))).
 pose(number:=ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc(and_right _ _ _ (and_right _ _ _ start))).
 pose(rec:=ArithmeticFusedPathDeclarationSelectedProduct.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held hit shape).
 pose(mm:=and_left _ _ _ mx). pose(mq:=and_left _ _ _ cfg).
 pose(incl:=ArithmeticFusedPathDeclarationHead.inside held). pose(sq:=ArithmeticFusedPathDeclarationHead.small held). pose(paid:=ArithmeticFusedPathDeclarationHead.funds held).
 pose(parts:=and_left _ _ _ (and_right _ _ _ inner)).
 pose(op:=and_left _ _ _ parts).
 pose(original:=ArithmeticFusedCompactSpineChild.operator G Q M(Succ(s 0))(s 1)(var name)a(pi(parent 0)(parent 1))(pi(o 0)(o 1))mq mm incl small op).
 pose(whole:=ArithmeticDevelopedClassifierNormal.fixed G Q M v(Succ(s 0))(s 1)(var name)(pi(o 0)(o 1))mq mm sq paid(and_left _ _ _ original)).
 pose(normal:=ArithmeticFusedZeroHead.first _ M ArithmeticBinaryConstructors.PiNode _ _ _ mm whole).
 pose(lk:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index G M(Succ(s 0))(s 1)name(s 2)(pi(o 0)(o 1))mm idx op)).
 pose(form:=ArithmeticFusedSelectedDependentReturn.formation G M(s 0)(s 2)(s 1)D A(pi B E)(r 7)(pi(o 0)(o 1))mm rec lk).
 assert(args:derives G(grades M(Succ(s 0))(s 1)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by field(and_left _ _ _ inner).
 assert(domain0:derives G(ArithmeticWorkerBodyLabelledLambda.sorted M(Succ(s 0))(s 1)(o 0)(o 2)(o 3)))by exact(and_left _ _ _ args).
 pose(low:=and_left _ _ _ (ArithmeticRankStampGrade.product_bounds G M(Succ(s 0))(s 1)(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(r 7)(r 8)mm normal
   (and_left _ _ _ args)(and_right _ _ _ args)(and_intro _ _ _ form number))).
 assert(after:derives G(grades(obs X)(Succ(s 0))(s 1)(parent 0)(parent 1)(parent 2)(parent 3)(parent 4)(parent 5)))by field(and_left _ _ _ outer).
 eapply(ArithmeticFusedSelectedResultCaptured.at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a(pi(parent 0)(parent 1))o Y ca i cb j _
 held hit shape mx inner idx my target).
 intros J f U V P da db m literal cfgP before max0.
 pose(cfgM:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters f M))).
 pose proof(m _ small)as sub;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in sub.
 pose proof(m _ op)as fn;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in fn.
 pose(prod:=ArithmeticBinaryConstructors.binary_equal J TPi(rn f(o 0))(rn f(o 1))(rn f(o 0))(pi U V)(eq_reflexivity _ _)literal).
 assert(chosen:derives J(ty(rename_parameters f M)(Succ(rn f(s 0)))(rn f(s 1))(var(rn f name))(pi(rn f(o 0))(pi U V)))).
 { eapply ArithmeticFactTransport.transport;[|exact fn];repeat first[split|exact tt|apply eq_reflexivity|exact prod]. }
 pose(old:=ArithmeticFusedCompactDependentFormation.from_typing_using J (rename_parameters f Q)(rename_parameters f M)(rn f v)(Succ(rn f(s 0)))(rn f(s 1))
   (var(rn f name))(rn f a)(rn f(parent 0))(rn f(parent 1))(rn f(o 0))U V(rn f(o 2))(rn f(o 3))
   (rn f(parent 2))(rn f(parent 3))(rn f(parent 4))(rn f(parent 5))(rn f(r 8))
   ltac:(lift m mq conditions_rename)cfgM ltac:(lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren)
   ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)(and_right _ _ _ sub)(and_left _ _ _ sub)chosen
   ltac:(lift m domain0 ArithmeticWorkerBodyLabelledLambda.sorted_rename)ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)
   ltac:(exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih))(m _ low)).
 exact(ArithmeticFusedPathDeclarationRootProduct.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ cfgM)
 (ArithmeticTypedSourceTransfer.joint _ _ cfgP)old before).
Qed.
Theorem selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o Y ca i cb j
 (X:=ArithmeticSelectedStampWitness.Settings(dst F T Z)PS R W M0)
 (M:=obs X)
 (held:held0 G Q F T Z(wide v)v r p q root s D C)(hit:derives G(point Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (shape:derives G(Eq V0(pi A(pi B E))))(mx:derives G(ready X))
 (outer:derives G(orig X(Succ(s 0))(s 1)(app(var name)a)x T1 parent))
 (inner:derives G(orig X(Succ(s 0))(s 1)(var name)a(pi(parent 0)(parent 1))o))
 (idx:derives G(num(obs X)name(s 2)))(my:derives G(models Y))(target:derives G(grades Y(Succ(s 0))(xt D A)B E ca i cb j))
 (small:derives G(typed Q(Succ(s 0))(s 1)(app(var name)a)(pi(parent 0)(parent 1))))(ih:derives G(prior M(r 8))):
 derives G(And(Eq(parent 3)i)(Eq(parent 5)j)).
Proof. eapply(selected_using G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o Y ca i cb j);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

Theorem at_frame_using G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent
 table copy cutoff replacement mark uf ux bl br Y ca i cb j
 (X:=ArithmeticSelectedStampWitness.Settings(dst F T Z)PS R W M0)
 (held:held0 G Q F T Z(wide v)v r p q root s D C)(hit:derives G(point Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (shape:derives G(Eq V0(pi A(pi B E))))(mx:derives G(ready X))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X table))
 (frame:ArithmeticFusedOccurrenceCopySpineFrame.frame G X table (Succ(s 0))(s 1) copy cutoff replacement mark
   (app(var name)a)x T1 parent uf ux bl br)
 (idx:derives G(num(obs X)name(s 2)))(my:derives G(models Y))(target:derives G(grades Y(Succ(s 0))(xt D A)B E ca i cb j))
 (node:derives G(Eq(s 4)(app(app(var name)a)x)))(ih:ArithmeticDevelopedLowerSortReturn.witness G (obs X)(r 8)):
 derives G(And(Eq(parent 3)i)(Eq(parent 5)j)).
Proof.
 pose (outer:=ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 pose(cfg:=ArithmeticFusedPathDeclarationHead.ready held). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ mx).
 pose(st:=and_left _ _ _ (ArithmeticFusedPathDeclarationHead.physical held)).
 pose(orig0:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ st))).
 assert(parent0:derives G(typed Q(Succ(s 0))(s 1)(app(app(var name)a)x)(s 5))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ orig0)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ orig0)]];
  repeat first[split|exact tt|apply eq_reflexivity|exact node]. }
 pose(small:=ArithmeticFusedCompactSpineChild.operator G Q(obs X)(Succ(s 0))(s 1)(app(var name)a)x(s 5)(pi(parent 0)(parent 1))
   mq mm(ArithmeticFusedPathDeclarationHead.inside held)parent0(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ outer)))).
 eapply (ArithmeticFusedSelectedProductFrame.at_frame G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent
    table copy cutoff replacement mark uf ux bl br Y ca i cb j _ held hit shape mx chart frame idx my target).
 - intros J f m equal;exact equal.
 - intros J f o A0 t B0 c0 i0 b0 j0 g al bl0 height m tag inside signed.
   pose (basis:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m held).
   rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in basis.
   pose proof (m _ shape) as shp;cbn [rename_formula] in shp;rewrite !ArithmeticBinaryConstructors.binary_rename in shp.
   pose proof (m _ target) as tar;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in tar.
   pose proof (m _ outer) as out;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,
     ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in out.
   exact (selected_using J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     (fun k=>rn f (parent k)) o _ _ _ _ _ basis
     ltac:(lift m hit ArithmeticFusedSymbolicOffsetEvidence.point_ren) shp
     ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) out inside
     ltac:(unfold num in idx;lift m idx fact_rename)
     ltac:(lift m my ArithmeticTypedSourceTransfer.models_rename) tar ltac:(pose proof(m _ small)as p0;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in p0;exact p0)
     ltac:(exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih))).
Qed.
Theorem at_frame G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent
 table copy cutoff replacement mark uf ux bl br Y ca i cb j
 (X:=ArithmeticSelectedStampWitness.Settings(dst F T Z)PS R W M0)
 (held:held0 G Q F T Z(wide v)v r p q root s D C)(hit:derives G(point Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (shape:derives G(Eq V0(pi A(pi B E))))(mx:derives G(ready X))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X table))
 (frame:ArithmeticFusedOccurrenceCopySpineFrame.frame G X table (Succ(s 0))(s 1) copy cutoff replacement mark
   (app(var name)a)x T1 parent uf ux bl br)
 (idx:derives G(num(obs X)name(s 2)))(my:derives G(models Y))(target:derives G(grades Y(Succ(s 0))(xt D A)B E ca i cb j))
 (node:derives G(Eq(s 4)(app(app(var name)a)x)))(ih:derives G(prior(obs X)(r 8))):
 derives G(And(Eq(parent 3)i)(Eq(parent 5)j)).
Proof. eapply(at_frame_using G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent table copy cutoff replacement mark uf ux bl br Y ca i cb j);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
End ArithmeticFusedFundedSelectedReturn.
Print Assumptions ArithmeticFusedFundedSelectedReturn.at_frame.
Print Assumptions ArithmeticFusedFundedSelectedReturn.at_frame_using.
