(** At a selected lambda, type the actual operand digit from the parent application's earlier stamp, then compare both grades through the signed firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationProductFormation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSortedOperand ArithmeticFusedOperandDigitCompact
 ArithmeticFusedOperandStamp ArithmeticFusedOperandNeutralChildren ArithmeticFusedOperandBranches ArithmeticSourceModelWitnesses ArithmeticFusedLambdaOperandRows ArithmeticFusedOperandLambda ArithmeticFusedOperandScene ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedMarkedOperandHistory
 ArithmeticParallelPassObservation ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticHereditaryNormalSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypingRowDescent ArithmeticFusedCompactVariableOrigin ArithmeticNeutralTraceReadback
 ArithmeticFusedRetainedPaidReturn ArithmeticFusedRetainedSortDescent ArithmeticFusedSortGradeInduction ArithmeticFusedFirstHighFormation ArithmeticFusedSelectedProductFrame ArithmeticFusedZeroHead
 ArithmeticCapturedBinderRows ArithmeticCallBounds ArithmeticRankStampNodes ArithmeticTypingOffsetParameters.
Module ArithmeticFusedOperandAtFiring.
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
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation body:=ArithmeticFusedOperandLambda.body_kind.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Ltac shapes h:=repeat first[rewrite ArithmeticBinaryConstructors.binary_rename in h|rewrite ArithmeticArgumentPruning.unary_rename in h].
Local Opaque iterate.

Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition method G Q K N F v r j a:=(derives G(stamp Q K N F v r j)+
 {U:term & {t:term & (derives G(Eq a(lam U t))*body G Q K N F v r U t)%type}})%type.
Definition literal G Q K N F v r j U t (e:body G Q K N F v r U t):method G Q K N F v r j(lam U t):=inr(existT _ U(existT _ t(eq_reflexivity G _,e))).
Lemma later G Q K N F v r j a J f(m:mv G J f)(h:method G Q K N F v r j a):
 method J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f v)(rr f r)(rn f j)(rn f a).
Proof. destruct h as [prev|[U[t[shape old]]]].
 - left;lift m prev ArithmeticFusedOperandStamp.row_ren.
 - right;exists(rn f U),(rn f t);split;[pose proof(m _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh;exact sh|
   exact(ArithmeticFusedOperandLambda.body_kind_up _ _ _ _ _ _ _ _ _ _ _ m old)].
Defined.

Lemma normal_operand G Q K N F T R budget v r j n k C D u a X x h y z d A g gv
 (resources:sup G Q K N F T R budget v r)(source:method G Q K N F v r j a)(place:derives G(scene Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)C a X))(subject:derives G(read K n k u a x h y))(cls:derives G(read K n k u X z d A))
 (formed:derives G(sorted(dst F T R)n D A g gv)):derives G(ty(dst F T R)n D y A).
Proof. destruct source as [prev|[U[t[shape way]]]].
 - exact(ArithmeticFusedOperandNeutralChildren.operand G Q K N F T R budget v r j n k C D u a X x h y z d A g gv resources prev place fit old subject cls formed).
 - exact(ArithmeticFusedOperandLambda.application_operand G Q K N F T R budget v r j n k C D u U t X x h y z d A g gv resources way place fit
 (ArithmeticFusedOperandBranches.change _ _ _ _ _ _ _ _ _ _ shape(eq_reflexivity _ _)old)(ArithmeticFusedOperandBranches.change_row _ _ _ _ _ _ _ _ _ _ shape subject)cls formed).
Qed.

Lemma at_classifier G Q K N F T R budget v r j n k C D u V a X x pass last len L i y z d A g gv (M:=dst F T R)
 (resources:sup G Q K N F T R budget v r)(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (fit:derives G(Le j(low Q)))(place:derives G(scene Q F v r n k C D u))(dep:derives G(depth(r 0)k n))(pt:derives G(point Q F r n k C D u V))
 (old:derives G(obs Q N j(Succ n)C a X))(sub:derives G(raw Q k u a x))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (classifier:derives G(read K n k u X z d A))(formed:derives G(sorted M n D A g gv))
 (source:method G Q K N F v r j a):derives G(ty M n D y A).
Proof.
 pose(bd:=ArithmeticFusedPathDeclarationProductRanks.qsize resources). pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready resources).
 pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)). pose(orig:=and_left _ _ _ (and_left _ _ _ old)).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 orig)(and_right _ _ _ bd))).
 pose(sx:=ArithmeticFusedSortedOperand.raw_scope _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ resources bs dep pt orig sub).
 eapply(ArithmeticFusedOperandDigitCompact.in_checker G Q M pass v n k u a x last len L i y _ mq mm fp(and_left _ _ _ bd)nn sub sx at0 normal start charge K
 (ArithmeticFusedPathDeclarationProductRanks.compact resources)bs bn).
 intros J f h m rd;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;shapes rd.
 pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in o;shapes o.
 pose proof(m _ classifier)as cls;rewrite ArithmeticCapturedBinderRows.row_ren in cls;shapes cls.
 exact(normal_operand J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)
 (ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f a)(rn f X)(rn f x)h(rn f y)(rn f z)(rn f d)(rn f A)(rn f g)(rn f gv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m resources)(later _ _ _ _ _ _ _ _ _ _ _ m source)
 ltac:(lift m place ArithmeticFusedOperandScene.scene_ren)(m _ fit)o rd cls ltac:(lift m formed ArithmeticWorkerBodyLabelledLambda.sorted_rename)).
Qed.

Theorem proper G Q K N F T R budget v r p q root s D C V0 name a X V A b B x pass last len L i y j g gv
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (credit:derives G(Le(iterate 1200 v)budget))(mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(callee:derives G(Eq u(lam A b)))(exposed:derives G(Eq V0(pi A B)))(idx:derives G(num Q name k))
 (operator0:derives G(ty Q(Succ n)(s 1)(var name)(pi X V)))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)(s 1)a X))(sub:derives G(raw Q k u a x))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (nfA:derives G(nf M n A))(formed:derives G(sorted M n D A g gv))(source:method G Q K N F v r j a):derives G(typed M n D y A).
Proof.
 apply and_intro;[|exact normal].
 pose(resources:=ArithmeticFusedPathDeclarationProductFormation.resources _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base credit mk lim mn).
 pose(place:=ArithmeticFusedOperandScene.initial _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base pt).
 pose(path:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))).
 pose(dep:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))path).
 eapply(ArithmeticFusedLambdaOperandRows.classifier G Q K F T R budget v r p q root s D C V0 name a X V A b B x _
 base mk bs bn pt callee exposed idx operator0(and_left _ _ _ (and_left _ _ _ old))sub nfA).
 intros J f d m cls;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename;shapes cls.
 pose proof(m _ old)as o;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren in o;shapes o.
 pose proof(m _ sub)as raw0;rewrite fact_rename in raw0;cbn[map]in raw0;shapes raw0.
 pose proof(m _ place)as w;rewrite ArithmeticFusedOperandScene.scene_ren in w.
 pose proof(m _ charge)as paid;unfold fee in paid;cbn[rename_formula]in paid;rewrite !iterate_rename in paid.
 eapply(at_classifier J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(ArithmeticTypingOffsetParameters.rename_parameters f F)
 (rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f j)(rn f n)(rn f k)(rn f(s 1))(rn f D)(rn f u)(rn f V0)(rn f a)(rn f X)
 (rn f x)(rr f pass)(rn f last)(rn f len)(rn f L)(rn f i)(rn f y)(rn f A)d(rn f A)(rn f g)(rn f gv)
 (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m resources)
 ltac:(pose proof(m _ bs)as b0;cbn[rename_formula]in b0;rewrite iterate_rename in b0;exact b0)
 ltac:(pose proof(m _ bn)as b0;cbn[rename_formula]in b0;rewrite iterate_rename in b0;exact b0)
 (m _ fit)w(m _ dep)ltac:(lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)o raw0 ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)
 ltac:(lift m at0 ArithmeticFusedMarkedOperandHistory.position_ren)ltac:(lift m normal ArithmeticHereditaryNormalSyntax.normal_rename)(m _ start)paid cls
 ltac:(lift m formed ArithmeticWorkerBodyLabelledLambda.sorted_rename)
 (later _ _ _ _ _ _ _ _ _ _ _ m source)).
Qed.
Theorem compare G Q K N F T R budget v r p q root s D C V0 name a X V A b B x pass last len L i y j ca av cb bv result c cv d dv label table m E origin cls variable rank ua body vb g al bl height
 (M:=dst F T R)(n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (credit:derives G(Le(iterate 1200 v)budget))(mk:derives G(conditions K))(mn:derives G(conditions N))(lim:derives G(upper K(iterate 1150 v)))
 (bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K)))
 (pt:derives G(point Q F r n k(s 1)D u V0))(callee:derives G(Eq u(lam A b)))(exposed:derives G(Eq V0(pi A B)))(idx:derives G(num Q name k))
 (operator0:derives G(ty Q(Succ n)(s 1)(var name)(pi X V)))(fit:derives G(Le j(low Q)))
 (old:derives G(obs Q N j(Succ n)(s 1)a X))(sub:derives G(raw Q k u a x))
 (fp:derives G(frame pass))(at0:derives G(pos pass n x last len L i y))(normal:derives G(nf M n y))(start:derives G(Le x(pass 0)))(charge:derives G(fee pass len v))
 (source:method G Q K N F v r j a)
 (mark:derives G(ArithmeticFusedSelectedProductFrame.functional label table m E origin cls variable rank ua body vb ca av cb bv g al bl height))
 (lower:(derives G(ArithmeticFusedSortGradeInduction.prior M rank)+derives G(Le rank(Succ(Succ Zero))))%type)
 (paid:derives G(ArithmeticFusedRetainedPaidReturn.returned M n D y A b B result(srt c)ca av cb bv))
 (seen:derives G(sorted M n D result d dv))(code:derives G(num M c cv)):derives G(And(Eq c d)(Eq cv dv)).
Proof.
 pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))).
 pose(cert:=and_left _ _ _ paid).
 pose(kids:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n A B mm(and_left _ _ _ cert)).
 pose(formation:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ cert))).
 pose(arg:=proper G Q K N F T R budget v r p q root s D C V0 name a X V A b B x pass last len L i y j ca av
  base credit mk mn lim bs bn pt callee exposed idx operator0 fit old sub fp at0 normal start charge(and_left _ _ _ kids)formation source).
 assert(prefix:derives G(ArithmeticFusedSortGradeInduction.prior M rank)).
 {destruct lower as [ih|two];[exact ih|exact(ArithmeticFusedFirstHighFormation.prefix _ _ _ mm two)]. }
 exact(ArithmeticFusedRetainedSortDescent.marked G label table m E origin cls variable rank ua body vb ca av cb bv g al bl height M n D y A b B result c cv d dv
  mark prefix mm paid arg seen code).
Qed.
End ArithmeticFusedOperandAtFiring.
Print Assumptions ArithmeticFusedOperandAtFiring.proper.
Print Assumptions ArithmeticFusedOperandAtFiring.compare.
