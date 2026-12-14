(** Reconstruct both checker rows of a functional argument to a selected
    operator. The subject comes from its actual digit, the classifier from
    the operator declaration and the normal annotation of the fired lambda. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationProductFormation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSortedOperand ArithmeticFusedOperandDigitCompact
 ArithmeticFusedLambdaOperandRows ArithmeticFusedLambdaOperandTyping ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedMarkedOperandHistory
 ArithmeticParallelPassObservation ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypingRowDescent ArithmeticFusedCompactVariableOrigin ArithmeticNeutralTraceReadback
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedSortDescent ArithmeticFusedSortGradeInduction ArithmeticFusedFirstHighFormation ArithmeticFusedSelectedProductFrame ArithmeticFusedZeroHead
 ArithmeticCapturedBinderRows ArithmeticCallBounds ArithmeticRankStampNodes ArithmeticTypingOffsetParameters.
Module ArithmeticFusedRetainedLambdaOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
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
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation input:=ArithmeticFusedLambdaOperandTyping.input.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Ltac shapes h:=repeat first[rewrite ArithmeticBinaryConstructors.binary_rename in h|rewrite ArithmeticArgumentPruning.unary_rename in h].
Local Opaque iterate.

Lemma at_classifier G Q K N F T R budget v r j n k C D u V U t e x pass last len L i y z d A g gv (M:=dst F T R)
 (resources:sup G Q K N F T R budget v r)(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (fit:derives G(Le j(low Q)))(window:derives G(win(ceil v)C D))(dep:derives G(depth(r 0)k n))(pt:derives G(point Q F r n k C D u V))
 (old:derives G(obs Q N j(Succ n)C(lam U t)(pi U(srt e))))(sub:derives G(raw Q k u(lam U t)x))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (classifier:derives G(read K n k u(pi U(srt e))z d A))(nfA:derives G(nf M n A))(formed:derives G(sorted M n D A g gv))
 (source:input G Q K N F v r j U t):derives G(ty M n D y A).
Proof.
 pose(bd:=ArithmeticFusedPathDeclarationProductRanks.qsize resources). pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready resources).
 pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)). pose(orig:=and_left _ _ _ (and_left _ _ _ old)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 orig)(and_right _ _ _ bd))).
 pose(sx:=ArithmeticFusedSortedOperand.raw_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ resources bs dep pt orig sub).
 eapply(ArithmeticFusedOperandDigitCompact.in_checker G Q M pass v n k u(lam U t)x last len L i y _ mq mm fp(and_left _ _ _ bd)nn sub sx at0 normal start charge K
 (ArithmeticFusedPathDeclarationProductRanks.compact resources)bs bn).
 intros J f h m rd;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;shapes rd.
 pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in o;shapes o.
 pose proof(m _ classifier)as cls;rewrite ArithmeticCapturedBinderRows.row_ren in cls;shapes cls.
 pose proof(m _ window)as w;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,ArithmeticFusedPathDeclarationProductWindow.ceiling_ren in w.
 exact(ArithmeticFusedLambdaOperandTyping.at_rows J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)
 (ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f V)(rn f U)(rn f t)(rn f e)(rn f x)h(rn f y)(rn f z)(rn f d)(rn f A)(rn f g)(rn f gv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m resources)(m _ fit)w(m _ dep)ltac:(lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)o rd cls
 ltac:(lift m nfA ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m formed ArithmeticWorkerBodyLabelledLambda.sorted_rename)
 (ArithmeticFusedLambdaOperandTyping.move_input _ _ _ _ _ _ _ _ _ _ _ _ m source)).
Qed.

Theorem proper G Q K N F T R budget v r p q root s D C V0 name U t e V A b B x pass last len L i y j g gv
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (credit:derives G(Le(iterate 1200 v)budget))(mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(callee:derives G(Eq u(lam A b)))(exposed:derives G(Eq V0(pi A B)))(idx:derives G(num Q name k))
 (operator0:derives G(ty Q(Succ n)(s 1)(var name)(pi(pi U(srt e))V)))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)(s 1)(lam U t)(pi U(srt e))))(sub:derives G(raw Q k u(lam U t)x))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (nfA:derives G(nf M n A))(formed:derives G(sorted M n D A g gv))(source:input G Q K N F v r j U t):derives G(typed M n D y A).
Proof.
 apply and_intro;[|exact normal].
 pose(resources:=ArithmeticFusedPathDeclarationProductFormation.resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base credit mk lim mn).
 pose(bounds:=ArithmeticFusedPathDeclarationSortRanks.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 pose(window:=ArithmeticFusedSymbolicTargetWindow.initial G(iterate 1150 v)(s 1)D(and_right _ _ _ bounds)).
 pose(path:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))).
 pose(dep:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))path).
 eapply(ArithmeticFusedLambdaOperandRows.classifier G Q K F T R budget v r p q root s D C V0 name(lam U t)(pi U(srt e))V A b B x _
 base mk bs bn pt callee exposed idx operator0(and_left _ _ _ (and_left _ _ _ old))sub nfA).
 intros J f d m cls;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;shapes cls.
 pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in o;shapes o.
 pose proof(m _ sub)as raw0;rewrite fact_rename in raw0;cbn[map]in raw0;shapes raw0.
 pose proof(m _ window)as w;rewrite ArithmeticFusedSymbolicTargetWindow.window_ren,iterate_rename in w.
 pose proof(m _ charge)as paid;unfold fee in paid;cbn[rename_formula]in paid;rewrite !iterate_rename in paid.
 eapply(at_classifier J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(ArithmeticTypingOffsetParameters.rename_parameters f F)
 (rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f(s 1))(rn f D)(rn f u)(rn f V0)(rn f U)(rn f t)(rn f e)
 (rn f x)(rr f pass)(rn f last)(rn f len)(rn f L)(rn f i)(rn f y)(rn f A)d(rn f A)(rn f g)(rn f gv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m resources)
 ltac:(pose proof(m _ bs)as b0;cbn[rename_formula]in b0;rewrite iterate_rename in b0;exact b0)
 ltac:(pose proof(m _ bn)as b0;cbn[rename_formula]in b0;rewrite iterate_rename in b0;exact b0)
 (m _ fit)w(m _ dep)ltac:(lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)o raw0 ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)
 ltac:(lift m at0 ArithmeticFusedMarkedOperandHistory.position_ren)ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)(m _ start)paid cls
 ltac:(lift m nfA ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m formed ArithmeticWorkerBodyLabelledLambda.sorted_rename)
 (ArithmeticFusedLambdaOperandTyping.move_input _ _ _ _ _ _ _ _ _ _ _ _ m source)).
Qed.
Theorem compare G Q K N F T R budget v r p q root s D C V0 name U t e V A b B x pass last len L i y j ca av cb bv result c cv d dv X table m E origin cls variable rank ua body vb g al bl height
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (credit:derives G(Le(iterate 1200 v)budget))(mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(callee:derives G(Eq u(lam A b)))(exposed:derives G(Eq V0(pi A B)))(idx:derives G(num Q name k))
 (operator0:derives G(ty Q(Succ n)(s 1)(var name)(pi(pi U(srt e))V)))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)(s 1)(lam U t)(pi U(srt e))))(sub:derives G(raw Q k u(lam U t)x))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (source:input G Q K N F v r j U t)
 (mark:derives G(ArithmeticFusedSelectedProductFrame.functional X table m E origin cls variable rank ua body vb ca av cb bv g al bl height))
 (lower:(derives G(ArithmeticFusedSortGradeInduction.prior M rank)+derives G(Le rank(Succ(Succ Zero))))%type)
 (paid:derives G(ArithmeticFusedRetainedPaidReturn.returned M n D y A b B result(srt c)ca av cb bv))
 (seen:derives G(sorted M n D result d dv))(code:derives G(num M c cv)):derives G(And(Eq c d)(Eq cv dv)).
Proof.
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))).
 pose(cert:=and_left _ _ _ paid).
 pose(kids:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A B mm(and_left _ _ _ cert)).
 pose(formation:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ cert))).
 pose(arg:=proper G Q K N F T R budget v r p q root s D C V0 name U t e V A b B x pass last len L i y j ca av
  base credit mk mn lim bs bn pt callee exposed idx operator0 fit old sub fp at0 normal start charge(and_left _ _ _ kids)formation source).
 assert(prefix:derives G(ArithmeticFusedSortGradeInduction.prior M rank)).
 {destruct lower as [ih|two];[exact ih|exact(ArithmeticFusedFirstHighFormation.prefix _ _ _ mm two)]. }
 exact(ArithmeticFusedRetainedSortDescent.marked G X table m E origin cls variable rank ua body vb ca av cb bv g al bl height M n D y A b B result c cv d dv
  mark prefix mm paid arg seen code).
Qed.
End ArithmeticFusedRetainedLambdaOperand.
Print Assumptions ArithmeticFusedRetainedLambdaOperand.proper.
Print Assumptions ArithmeticFusedRetainedLambdaOperand.compare.
