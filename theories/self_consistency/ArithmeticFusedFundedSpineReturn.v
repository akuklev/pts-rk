(** Recover both component formations at an actual delayed firing on a
    physically reached application. The observer is the destination from
    the original path. The small parent typing funds every spine step. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedSpineLeaf ArithmeticFusedFundedSpinePrice
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticFusedOccurrenceCopySpineLocate
 ArithmeticFusedOccurrenceCopySpineClosed ArithmeticOccurrenceCopyDescent ArithmeticFusedSpineCapturedPrice ArithmeticFusedSpineFiringFormation
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedCompactSpineChild ArithmeticFusedCompactDependentFormation ArithmeticFusedSortGradeInduction ArithmeticFusedPathDeclarationHead
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationSelectedProduct ArithmeticFusedPathDeclarationProductReceipt
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicCapturedFrontier ArithmeticProjectedBinderBudget
 ArithmeticRankedLookupInterfaces ArithmeticTypedSourcePackets ArithmeticFusedRetainedSelectedDomain ArithmeticFusedMarkedCallerReturn ArithmeticTypingFunctionality
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticNeutralSpineGrade ArithmeticWorkerBodyLabelledLambda ArithmeticTypedProductGrades ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticParallelPassViewSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedFundedSpineReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation app:=(binary TApp).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation src:=ArithmeticFusedFundedSpinePrice.source. Local Abbreviation dst:=ArithmeticFusedSpineCapturedPrice.checker.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation priced:=ArithmeticNeutralSpineGrade.priced.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation frame:=ArithmeticFusedOccurrenceCopySpineFrame.frame.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation recpt:=ArithmeticFusedPathDeclarationProductReceipt.receipt.
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation pass:=ArithmeticParallelPassObservation.frame. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior. Local Abbreviation ranks:=ArithmeticTypedProductGrades.bounds.
Local Abbreviation held0:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation target:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma operator G X e w n D A B g f x T o uf ux bl br (Q:=src e)(M:=obs X)(model_eq:dst e=M)(depth:e 1=Succ n)
 (mx:derives G(ready X))(mq:derives G(conditions Q))(sq:derives G(size Q w))(paid:derives G(funds w M))
 (rt:derives G(recpt M n(e 3)(e 2)D A B g))(number:derives G(num M g(e 24)))(room:derives G(Le(e 6)(e 25)))
 (ct:derives G(chart X(e 0)))(cc:derives G(cm(box e)))
 (fr:frame G X(e 0)(e 1)(e 2)(box e)(e 3)(e 4)(e 5)f x T o uf ux bl br)
 (small:derives G(typed Q(e 1)(e 2)(app f x)T)):derives G(Or(inert(e 25)uf)(priced M(e 24)(e 1)(e 2)(pi(o 0)(o 1)))).
Proof.
 destruct fr as [source fn arg left right top copied].
 pose(mm:=and_left _ _ _ mx). pose(inc:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M w sq paid)).
 pose(child:=ArithmeticFusedCompactSpineChild.operator G Q M(e 1)(e 2)f x T(pi(o 0)(o 1))mq mm inc small(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ source)))).
 eapply or_elim;[exact(ArithmeticFusedSelectedSpineLeaf.leaf_or_app G X(e 1)(e 2)f x T o mx source)| |].
 - pose(choice:=ArithmeticFusedOccurrenceCopySpineTerminal.at_leaf _ X(e 1)(e 2)(box e)(e 3)(e 4)(e 5)f(o 10)(pi(o 0)(o 1))uf bl
   (under _ _ _ mx)(under _ _ _ cc)(under _ _ _ left)(here _ _)).
   eapply or_elim;[exact choice|apply or_left|apply or_right].
   + eapply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|apply under,under].
     eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3(and_left _ _ _ left)))|exact room].
   + rewrite depth in child|-*. eapply(ArithmeticFusedFundedSpinePrice.price _ Q M w n(e 3)(e 2)D A B g(e 24)f(pi(o 0)(o 1))).
     all:try(apply under,under;first[assumption|exact(and_left _ _ _ child)]).
     match goal with |-derives (?H::?J) _=>field(here J H)end.
 - eapply(ArithmeticFusedFundedSpinePrice.through _ X e w n D A B g f(pi(o 0)(o 1))(o 10)uf bl model_eq depth).
   all:first[apply here|apply under;assumption].
Qed.

Definition inputs table n C k u mark (cb:nat->term) M rank cap Q (i:nat):=nth i
 [table;n;C;k;u;mark;cb 0;cb 1;cb 2;cb 3;Zero;Zero;Zero;Zero;Zero;Zero;
  syntax_bound M;normal_bound M;worker_bound M;entry_bound M;syntax_table M;normal_table M;worker_table M;entry_table M;rank;cap;
  syntax_bound Q;normal_bound Q;worker_bound Q;entry_bound Q;syntax_table Q;normal_table Q;worker_table Q;entry_table Q]Zero.

Theorem at_site_using G Q F P R v r p q root s D C V0 A B PS Y W Z
 f x L H o table cb mark uf ux bl br pass0 end0 len word i y U V ca av cd bv
 (X:=ArithmeticSelectedStampWitness.Settings(target F P R)PS Y W Z)(M:=obs X)(n:=s 0)(E:=s 1)
 (held:held0 G Q F P R(wide v)v r p q root s D C)(hit:derives G(point Q F r n(s 2)E D(s 3)V0))
 (shape:derives G(Eq V0(pi A B)))(mx:derives G(ready X))(ct:derives G(chart X table))(cc:derives G(cm cb))
 (fr:frame G X table(Succ n)E cb(s 2)(s 3)mark f x(pi L H)o uf ux bl br)(node:derives G(Eq(s 4)(app f x)))
 (pm:derives G(pass pass0))(path:derives G(hist(pass0 0)(pass0 5)n uf end0 len word))(index:derives G(Le i len))
 (at_y:derives G(digit word(Succ(pass0 0))i y))(fires:derives G(lam y))(ret:derives G(Eq(o 1)(pi U V)))
 (after:derives G(grades M(Succ n)E L H ca av cd bv))(ih:ArithmeticDevelopedLowerSortReturn.witness G M(r 8)):
 derives G(And(ranks(o 3)(o 5)(r 8))(grades M(Succ(Succ n))(xt E(o 0))U V ca av cd bv)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationHead.ready held). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ mx).
 pose(incl:=ArithmeticFusedPathDeclarationHead.inside held). pose(sq:=ArithmeticFusedPathDeclarationHead.small held). pose(paid:=ArithmeticFusedPathDeclarationHead.funds held).
 pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg)))).
 pose(inc0:=ArithmeticFusedPathDeclarationSourcePrefix.includes _ _ mf).
 pose(start:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))))).
 pose(number:=ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc0(and_right _ _ _ (and_right _ _ _ start))).
 pose(rec:=ArithmeticFusedPathDeclarationSelectedProduct.physical _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ held hit shape).
 pose(st:=and_left _ _ _ (ArithmeticFusedPathDeclarationHead.physical held)).
 pose(orig0:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ st))).
 pose(src0:=ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr).
 pose(parts:=and_left _ _ _ (and_right _ _ _ src0)).
 assert(known:derives G(ty M(Succ n)E(app f x)(pi L H)))by field(and_left _ _ _ src0).
 assert(old:derives G(typed Q(Succ n)E(app f x)(s 5))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ orig0)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ orig0)]];eqs. }
 pose(local1:=ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing [Succ n;E;app f x;s 5]incl(and_left _ _ _ old)).
 pose(et:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _(original_model _ _ mm)(normal_model _ _ mm)local1 known).
 assert(small:derives G(typed Q(Succ n)E(app f x)(pi L H))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old)];eqs|exact(and_right _ _ _ old)]. }
 pose(cap:=Add(cb 0)(radius pass0)). pose(e:=inputs table(Succ n)E(s 2)(s 3)mark cb M(r 8)cap Q).
 assert(frame0:frame G X(e 0)(e 1)(e 2)(box e)(e 3)(e 4)(e 5)f x(pi L H)o uf ux bl br)by(destruct fr;constructor;assumption).
 pose(choice:=operator G X e v n D A B(r 7)f x(pi L H)o uf ux bl br eq_refl eq_refl mx mq sq paid rec number
   (ArithmeticAdditionCancellation.extend_right _ _ _)ct cc frame0 small).
 pose(value:=ArithmeticFusedSpineFiringFormation.at_digit G pass0 n uf end0 len word i y cap _ pm(ArithmeticDigitBounds.extend_left _ _ _)path index at_y fires choice).
 assert(id:derives G(ArithmeticTypedSourceTransfer.includes M M))by(apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mm)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mm)|apply and_intro;apply reflexive]]).
 pose(cost:=and_left _ _ _ (ArithmeticFusedSpineCapturedPrice.propagate G X M(r 8)(Succ n)E f x(pi L H)o mm id src0 value)).
 pose(ec:=ArithmeticBinaryConstructors.binary_equal G TPi(o 0)(o 1)(o 0)(pi U V)(eq_reflexivity _ _)ret).
 assert(op:derives G(ty M(Succ n)E f(pi(o 0)(pi U V))))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ parts)];eqs).
 assert(dom:derives G(ArithmeticWorkerBodyLabelledLambda.sorted M(Succ n)E(o 0)(o 2)(o 3)))by(apply and_intro;field parts).
 apply and_intro;[exact cost|exact(ArithmeticFusedCompactDependentFormation.from_typing_using G Q M v(Succ n)E f x L H(o 0)U V(o 2)(o 3)ca av cd bv(r 8)mq mm sq paid
   (and_right _ _ _ small)(and_left _ _ _ small)op dom after ih(and_left _ _ _ cost))].
Qed.
Theorem at_site G Q F P R v r p q root s D C V0 A B PS Y W Z
 f x L H o table cb mark uf ux bl br pass0 end0 len word i y U V ca av cd bv
 (X:=ArithmeticSelectedStampWitness.Settings(target F P R)PS Y W Z)(M:=obs X)(n:=s 0)(E:=s 1)
 (held:held0 G Q F P R(wide v)v r p q root s D C)(hit:derives G(point Q F r n(s 2)E D(s 3)V0))
 (shape:derives G(Eq V0(pi A B)))(mx:derives G(ready X))(ct:derives G(chart X table))(cc:derives G(cm cb))
 (fr:frame G X table(Succ n)E cb(s 2)(s 3)mark f x(pi L H)o uf ux bl br)(node:derives G(Eq(s 4)(app f x)))
 (pm:derives G(pass pass0))(path:derives G(hist(pass0 0)(pass0 5)n uf end0 len word))(index:derives G(Le i len))
 (at_y:derives G(digit word(Succ(pass0 0))i y))(fires:derives G(lam y))(ret:derives G(Eq(o 1)(pi U V)))
 (after:derives G(grades M(Succ n)E L H ca av cd bv))(ih:derives G(prior M(r 8))):
 derives G(And(ranks(o 3)(o 5)(r 8))(grades M(Succ(Succ n))(xt E(o 0))U V ca av cd bv)).
Proof. eapply(at_site_using G Q F P R v r p q root s D C V0 A B PS Y W Z f x L H o table cb mark uf ux bl br pass0 end0 len word i y U V ca av cd bv);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
End ArithmeticFusedFundedSpineReturn.
Print Assumptions ArithmeticFusedFundedSpineReturn.at_site.
Print Assumptions ArithmeticFusedFundedSpineReturn.at_site_using.
