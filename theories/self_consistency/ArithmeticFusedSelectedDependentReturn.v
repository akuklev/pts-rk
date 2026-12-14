(** At the selected application of a copied spine the lookup declaration
    gives the strict domain-grade bound. The caller's two grades then match
    the signed product, including for a higher-order operand. *)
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
 ArithmeticNormalizedProgram ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedDependentReturn.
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

Lemma formation G Q n k C D A B g X (mq:derives G(conditions Q))(root:derives G(recpt Q n k C D A B g))
 (lk:derives G(raw Q Lookup[C;k;X])):derives G(ty Q(Succ n)C X(srt g)).
Proof.
 eapply(ArithmeticFusedPathDeclarationProductReceipt.open0 _ _ _ _ _ _ _ _ _ _ root).
 intros J f U V ca i cb j m fields;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose(cfg:=ltac:(lift m mq conditions_rename):derives J(conditions(rename_parameters f Q))).
 pose(e:=ArithmeticLookupFunctionality.lookup_unique _ _ _ (rn f C)(rn f k)(pi U V)(rn f X)(original_model _ _ cfg)(and_left _ _ _ fields)ltac:(lift m lk fact_rename)).
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ fields))];repeat first[split|exact tt|apply eq_reflexivity|exact e].
Qed.
Lemma strict G X M w n k C D A B g rank name y result o
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))
 (src:derives G(orig X(Succ n)C(var name)y result o))(idx:derives G(num(obs X)name k))
 (root:derives G(recpt(obs X)n k C D A B g))(number:derives G(num(obs X)g rank)):derives G(Le(Succ(o 3))rank).
Proof.
 pose(Q:=obs X). pose(mq:=and_left _ _ _ mx). pose(terms:=and_left _ _ _ (and_right _ _ _ src)).
 pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M w sq paid)).
 pose(get:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index G Q(Succ n)C name k(pi(o 0)(o 1))mq idx ltac:(field terms))).
 pose(well:=formation G Q n k C D A B g(pi(o 0)(o 1))mq root get).
 pose(na:=ArithmeticDevelopedClassifierNormal.fixed G Q M w(Succ n)C y(o 0)mq mm sq paid ltac:(field terms)).
 assert(gs:derives G(grades Q(Succ n)C(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by field(and_left _ _ _ src).
 pose(cs:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ incl gs).
 eapply and_left;eapply(ArithmeticRankStampGrade.product_bounds G M(Succ n)C(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)g rank mm na(and_left _ _ _ cs)(and_right _ _ _ cs)).
 apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing _ incl well)|
 exact(ArithmeticTypedSourceTransfer.numeric G Q M Natural _ incl number)].
Qed.

Theorem selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent o Y ca i cb j M w
 (X:=ArithmeticSelectedStampWitness.Settings(dst F T Z)PS R W M0)
 (held:held0 G Q F T Z(wide v)v r p q root s D C)(hit:derives G(point Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (shape:derives G(Eq V0(pi A(pi B E))))(mx:derives G(ready X))
 (outer:derives G(orig X(Succ(s 0))(s 1)(app(var name)a)x T1 parent))
 (inner:derives G(orig X(Succ(s 0))(s 1)(var name)a(pi(parent 0)(parent 1))o))
 (idx:derives G(num(obs X)name(s 2)))(my:derives G(models Y))(target:derives G(grades Y(Succ(s 0))(xt D A)B E ca i cb j))
 (mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))(ih:derives G(prior M(r 8))):
 derives G(And(Eq(parent 3)i)(Eq(parent 5)j)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationHead.ready held).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(inc:=ArithmeticFusedPathDeclarationSourcePrefix.includes _ _ mf).
 pose(start:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))))).
 pose(number:=ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc(and_right _ _ _ (and_right _ _ _ start))).
 pose(rec:=ArithmeticFusedPathDeclarationSelectedProduct.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held hit shape).
 pose(low:=strict G X M w(s 0)(s 2)(s 1)D A(pi B E)(r 7)(r 8)name a(pi(parent 0)(parent 1))o mx mm sq paid inner idx rec number).
 assert(after:derives G(grades(obs X)(Succ(s 0))(s 1)(parent 0)(parent 1)(parent 2)(parent 3)(parent 4)(parent 5)))by field(and_left _ _ _ outer).
 eapply(ArithmeticFusedSelectedResultCaptured.at_selected G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a(pi(parent 0)(parent 1))o Y ca i cb j _
 held hit shape mx inner idx my target).
 intros J f U V P da db m literal cfgP before max0.
 pose proof(m _ inner)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in src.
 pose(cfgM:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters f M))).
 pose(old:=ArithmeticFusedSpineDependentFormation.both J (ArithmeticSelectedStampWitness.ren f X)(rename_parameters f M)(rn f w)(Succ(rn f(s 0)))(rn f(s 1))
 (var(rn f name))(rn f a)(rn f(parent 0))(rn f(parent 1))(ArithmeticParallelPassBounds.acted f o)U V
 (rn f(parent 2))(rn f(parent 3))(rn f(parent 4))(rn f(parent 5))(rn f(r 8))
 ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)cfgM ltac:(lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren)
 ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)src literal ltac:(lift m after ArithmeticRankedLookupInterfaces.grades_ren)
 ltac:(lift m ih ArithmeticFusedSortGradeInduction.prior_ren)(m _ low)).
 exact(ArithmeticFusedPathDeclarationRootProduct.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ cfgM)
 (ArithmeticTypedSourceTransfer.joint _ _ cfgP)old before).
Qed.

Theorem at_frame G Q F T Z v r p q root s D C V0 A B E PS R W M0 name a x T1 parent
 table copy cutoff replacement mark uf ux bl br Y ca i cb j M w
 (X:=ArithmeticSelectedStampWitness.Settings(dst F T Z)PS R W M0)
 (held:held0 G Q F T Z(wide v)v r p q root s D C)(hit:derives G(point Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (shape:derives G(Eq V0(pi A(pi B E))))(mx:derives G(ready X))
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X table))
 (frame:ArithmeticFusedOccurrenceCopySpineFrame.frame G X table (Succ(s 0))(s 1) copy cutoff replacement mark
   (app(var name)a)x T1 parent uf ux bl br)
 (idx:derives G(num(obs X)name(s 2)))(my:derives G(models Y))(target:derives G(grades Y(Succ(s 0))(xt D A)B E ca i cb j))
 (mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))(ih:derives G(prior M(r 8))):
 derives G(And(Eq(parent 3)i)(Eq(parent 5)j)).
Proof.
 pose (outer:=ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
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
   exact (selected J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
     (fun k=>rn f (parent k)) o _ _ _ _ _ (rename_parameters f M) (rn f w) basis
     ltac:(lift m hit ArithmeticFusedSymbolicOffsetEvidence.point_ren) shp
     ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren) out inside
     ltac:(unfold num in idx;lift m idx fact_rename)
     ltac:(lift m my ArithmeticTypedSourceTransfer.models_rename) tar ltac:(lift m mm conditions_rename)
     ltac:(lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren)
     ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
     ltac:(lift m ih ArithmeticFusedSortGradeInduction.prior_ren)).
Qed.
End ArithmeticFusedSelectedDependentReturn.
Print Assumptions ArithmeticFusedSelectedDependentReturn.selected.
Print Assumptions ArithmeticFusedSelectedDependentReturn.at_frame.
