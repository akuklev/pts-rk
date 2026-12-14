(** The selected operator's literal substitution identifies the runtime
    domain with the operand's original sort. An actual compound operand
    can then be priced at every callee grade and every retained depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationProductFormation
 ArithmeticFusedPathDeclarationProductClock ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicTargetWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSortedOperandTyping ArithmeticFusedRetainedSelectedDomain ArithmeticFusedRetainedPaidReturn
 ArithmeticFusedPaidClassifierAgreement ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedMarkedOperandHistory ArithmeticParallelPassObservation
 ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax ArithmeticFactTransport
 ArithmeticOperationLeaves ArithmeticNaturalFunctionality ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypingRowDescent
 ArithmeticFusedCompactVariableOrigin ArithmeticNeutralTraceReadback ArithmeticBinderSkeletonCertified.
Module ArithmeticFusedRetainedSortedPrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort). Local Abbreviation pi:=(binary TPi).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs). Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation upper:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation fee:=ArithmeticNeutralTraceReadback.fields. Local Abbreviation row:=ArithmeticFusedPathDeclarationProductClock.row.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation ret:=ArithmeticFusedRetainedPaidReturn.returned. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Lemma domain G Q F T R budget v r p q root s D C V0 name e V A B
 (base:basis G Q F T R budget v r p q root s D C)(pt:derives G(point Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (exposed:derives G(Eq V0(pi A B)))(idx:derives G(num Q name(s 2)))(fn:derives G(ty Q(Succ(s 0))(s 1)(var name)(pi(srt e)V))):
 derives G(Eq A(srt e)).
Proof.
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))).
 pose(op:=ArithmeticFusedRetainedSelectedDomain.classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base pt idx fn).
 assert(whole:derives G(raw(dst F T R)Substitute[s 2;s 3;pi(srt e)V;pi A B]))by(eapply ArithmeticFactTransport.transport;[|exact op];eqs).
 exact(ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ mm)
   (ArithmeticFusedRetainedSelectedDomain.domain _ _ _ _ _ _ _ _ mm whole)).
Qed.

Theorem compare G Q K N F T R budget v r p q root s D C V0 name a e V A t B x pass last len L i y j result c cv d dv ca av cb bv
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (credit:derives G(Le(iterate 1200 v)budget))(mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(exposed:derives G(Eq V0(pi A B)))(idx:derives G(num Q name k))
 (fn:derives G(ty Q(Succ n)(s 1)(var name)(pi(srt e)V)))(fit:derives G(Le j(low Q)))(old:derives G(obs Q N j(Succ n)(s 1)a(srt e)))
 (sub:derives G(raw Q Substitute[k;u;a;x]))(fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))
 (start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))(source:(derives G(row Q K N F v r j)+derives G(pure(normal_bound Q)a))%type)
 (paid:derives G(ret M n D y A t B result(srt c)ca av cb bv))(seen:derives G(sorted M n D result d dv))(code:derives G(num M c cv)):
 derives G(And(Eq c d)(Eq cv dv)).
Proof.
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))).
 pose(sup:=ArithmeticFusedPathDeclarationProductFormation.resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base credit mk lim mn).
 pose(bounds:=ArithmeticFusedPathDeclarationSortRanks.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 pose(win:=ArithmeticFusedSymbolicTargetWindow.initial G(iterate 1150 v)(s 1)D(and_right _ _ _ bounds)).
 pose(path:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))).
 pose(dep:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))path).
 pose(obs0:=ArithmeticFusedSortedOperandTyping.proper G Q K N M F T R budget v r n k(s 1)D u V0 a e x pass last len L i y j
   sup bs bn win dep pt fit old sub mm fp at0 normal start charge source).
 pose(ea:=symmetry _ _ _ (domain _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base pt exposed idx fn)).
 assert(arg:derives G(ArithmeticFusedCompactVariableOrigin.typed M n D y A)).
 {apply and_intro;[|exact(and_right _ _ _ (and_left _ _ _ obs0))].
  eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ obs0))];eqs. }
 pose(cert:=and_left _ _ _ paid). pose(reads:=and_right _ _ _ paid).
 pose(matches:=ArithmeticFusedPaidClassifierAgreement.sort_code G M n D y A t B result c d ca av cb bv mm(and_left _ _ _ cert)(and_right _ _ _ cert)arg
   ltac:(apply imp_intro,false_elim;eapply imp_elim;[apply under;exact(and_right _ _ _ obs0)|apply here])
   (and_left _ _ _ reads)(and_right _ _ _ reads)(and_left _ _ _ seen)).
 apply and_intro;[exact matches|]. eapply ArithmeticNaturalFunctionality.natural_unique;[exact(original_model _ _ mm)|exact code|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ seen)];split;[apply symmetry;exact matches|split;[apply eq_reflexivity|exact tt]].
Qed.
End ArithmeticFusedRetainedSortedPrice.
Print Assumptions ArithmeticFusedRetainedSortedPrice.compare.
