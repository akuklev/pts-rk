(** A functional operand at the actual retained call, with arbitrary
    original classifier. A variable-bodied lambda discharges the body
    query directly at every retained cutoff. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationProductFormation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSortedOperand ArithmeticFusedOperandDigitCompact
 ArithmeticFusedLambdaOperandRows ArithmeticFusedOperandLambda ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedMarkedOperandHistory
 ArithmeticParallelPassObservation ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypingRowDescent ArithmeticFusedCompactVariableOrigin ArithmeticNeutralTraceReadback
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedSortDescent ArithmeticFusedSortGradeInduction ArithmeticFusedFirstHighFormation ArithmeticFusedSelectedProductFrame ArithmeticFusedZeroHead
 ArithmeticCapturedBinderRows ArithmeticCallBounds ArithmeticRankStampNodes ArithmeticTypingOffsetParameters.
From PTSrk.SelfConsistency Require Import ArithmeticFusedOperandAtFiring.
Module ArithmeticFusedDependentLambdaReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw Q k u a x:=(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[k;u;a;x]).
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation upper:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation read:=ArithmeticCapturedBinderRows.row. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation input:=ArithmeticFusedOperandLambda.body_kind.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.

Lemma at_classifier G Q K N F T R budget v r j n k C D u V U t X x pass last len L i y z d A g gv (M:=dst F T R)
 (resources:sup G Q K N F T R budget v r)(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (fit:derives G(Le j(low Q)))(place:derives G(scene Q F v r n k C D u))(dep:derives G(depth(r 0)k n))(pt:derives G(point Q F r n k C D u V))
 (old:derives G(obs Q N j(Succ n)C(lam U t)X))(sub:derives G(raw Q k u(lam U t)x))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (classifier:derives G(read K n k u X z d A))(formed:derives G(sorted M n D A g gv))
 (source:input G Q K N F v r U t):derives G(ty M n D y A).
Proof.
 exact (ArithmeticFusedOperandAtFiring.at_classifier G Q K N F T R budget v r j n k C D u V (lam U t) X x pass last len L i y z d A g gv
   resources bs bn fit place dep pt old sub fp at0 normal start charge classifier formed (ArithmeticFusedOperandAtFiring.literal G Q K N F v r j U t source)).
Qed.

Theorem proper G Q K N F T R budget v r p q root s D C V0 name U t X V A b B x pass last len L i y j g gv
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (credit:derives G(Le(iterate 1200 v)budget))(mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(callee:derives G(Eq u(lam A b)))(exposed:derives G(Eq V0(pi A B)))(idx:derives G(num Q name k))
 (operator0:derives G(ty Q(Succ n)(s 1)(var name)(pi X V)))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)(s 1)(lam U t)X))(sub:derives G(raw Q k u(lam U t)x))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (nfA:derives G(nf M n A))(formed:derives G(sorted M n D A g gv))(source:input G Q K N F v r U t):derives G(typed M n D y A).
Proof.
 exact (ArithmeticFusedOperandAtFiring.proper G Q K N F T R budget v r p q root s D C V0 name (lam U t) X V A b B x pass last len L i y j g gv
   base credit mk mn lim bs bn pt callee exposed idx operator0 fit old sub fp at0 normal start charge nfA formed (ArithmeticFusedOperandAtFiring.literal G Q K N F v r j U t source)).
Qed.
Theorem compare G Q K N F T R budget v r p q root s D C V0 name U t X V A b B x pass last len L i y j ca av cb bv result c cv d dv label table m E origin cls variable rank ua body vb g al bl height
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (credit:derives G(Le(iterate 1200 v)budget))(mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(callee:derives G(Eq u(lam A b)))(exposed:derives G(Eq V0(pi A B)))(idx:derives G(num Q name k))
 (operator0:derives G(ty Q(Succ n)(s 1)(var name)(pi X V)))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)(s 1)(lam U t)X))(sub:derives G(raw Q k u(lam U t)x))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (source:input G Q K N F v r U t)
 (mark:derives G(ArithmeticFusedSelectedProductFrame.functional label table m E origin cls variable rank ua body vb ca av cb bv g al bl height))
 (lower:(derives G(ArithmeticFusedSortGradeInduction.prior M rank)+derives G(Le rank(Succ(Succ Zero))))%type)
 (paid:derives G(ArithmeticFusedRetainedPaidReturn.returned M n D y A b B result(srt c)ca av cb bv))
 (seen:derives G(sorted M n D result d dv))(code:derives G(num M c cv)):derives G(And(Eq c d)(Eq cv dv)).
Proof.
 exact (ArithmeticFusedOperandAtFiring.compare G Q K N F T R budget v r p q root s D C V0 name (lam U t) X V A b B x pass last len L i y j ca av cb bv result c cv d dv
   label table m E origin cls variable rank ua body vb g al bl height base credit mk mn lim bs bn pt callee exposed idx operator0 fit old sub
   fp at0 normal start charge (ArithmeticFusedOperandAtFiring.literal G Q K N F v r j U t source) mark lower paid seen code).
Qed.
End ArithmeticFusedDependentLambdaReturn.
Print Assumptions ArithmeticFusedDependentLambdaReturn.proper.
Print Assumptions ArithmeticFusedDependentLambdaReturn.compare.
