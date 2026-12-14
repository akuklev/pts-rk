(** At an actual lambda digit of the copied operator, the retained-variable
    alternative is impossible. This recovers a strict domain bound through
    any number of original applications and pays for both component sorts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedSpineLeaf ArithmeticFusedSpineCapturedPrice
 ArithmeticFusedOccurrenceCopySpineFrame ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineLocate
 ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticOccurrenceCopyDescent ArithmeticFusedRetainedSelectedDomain ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationProductReceipt ArithmeticTypedSourcePackets ArithmeticNeutralSpineGrade
 ArithmeticDiscreteOrder ArithmeticFusedSortGradeInduction ArithmeticFusedSpineDependentFormation ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticBoundedDigits
 ArithmeticApplicationHistoryGuard ArithmeticTypedEnvironmentSyntax ArithmeticLambdaWorkerProfile ArithmeticFusedBinderInertHistory ArithmeticTypedProductGrades.
Module ArithmeticFusedSpineFiringFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation recpt:=ArithmeticFusedPathDeclarationProductReceipt.receipt.
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation priced:=ArithmeticNeutralSpineGrade.priced.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation checker:=ArithmeticFusedSpineCapturedPrice.checker. Local Abbreviation ranks:=ArithmeticTypedProductGrades.bounds.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation frame:=ArithmeticFusedOccurrenceCopySpineFrame.frame. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius. Local Abbreviation pass:=ArithmeticParallelPassObservation.frame.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.

Lemma operator G X e w n D A B g f x T o uf ux bl br (M:=checker e)(depth:e 1=Succ n)
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))
 (rt:derives G(recpt(obs X)n(e 3)(e 2)D A B g))(number:derives G(num(obs X)g(e 24)))(room:derives G(Le(e 6)(e 25)))
 (ct:derives G(chart X(e 0)))(cc:derives G(cm(box e)))
 (fr:frame G X(e 0)(e 1)(e 2)(box e)(e 3)(e 4)(e 5)f x T o uf ux bl br):
 derives G(Or(inert(e 25)uf)(priced M(e 24)(e 1)(e 2)(pi(o 0)(o 1)))).
Proof.
 destruct fr as [src fn arg left right top copied].
 eapply or_elim;[exact(ArithmeticFusedSelectedSpineLeaf.leaf_or_app G X(e 1)(e 2)f x T o mx src)| |].
 - pose(choice:=ArithmeticFusedOccurrenceCopySpineTerminal.at_leaf _ X(e 1)(e 2)(box e)(e 3)(e 4)(e 5)f(o 10)(pi(o 0)(o 1))uf bl
   (under _ _ _ mx)(under _ _ _ cc)(under _ _ _ left)(here _ _)).
   eapply or_elim;[exact choice|apply or_left|apply or_right].
   + eapply ArithmeticFusedOccurrenceCopySpineLocate.from_atom;[eapply and_left;apply here|apply under,under].
     eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 3(and_left _ _ _ left)))|exact room].
   + rewrite depth. eapply(ArithmeticFusedSpineCapturedPrice.selected_operator _ X M w n(e 3)(e 2)D A B g(e 24)f x T o).
     all:try(apply under,under;first[assumption|rewrite depth in src;exact src]).
     match goal with |-derives (?H::?J) _=>field(here J H)end.
 - eapply(ArithmeticFusedSpineCapturedPrice.through _ X e w n D A B g f(pi(o 0)(o 1))(o 10)uf bl depth).
   all:first[apply here|apply under;assumption].
Qed.

Lemma at_digit G p n uf end0 len H i y cap Z (pm:derives G(pass p))(room:derives G(Le(radius p)cap))
 (path:derives G(hist(p 0)(p 5)n uf end0 len H))(index:derives G(Le i len))(at_y:derives G(digit H(Succ(p 0))i y))
 (fires:derives G(lam y))(choice:derives G(Or(inert cap uf)Z)):derives G Z.
Proof.
 pose(first:=ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ path).
 pose(enddigit:=ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ path).
 pose(run:=ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ path).
 pose(suffix:=ArithmeticLambdaWorkerProfile.trim G(p 0)(p 5)n H i y end0(transitive _ _ _ _ index(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ path))
   enddigit at_y(ArithmeticNormalHistoryTraversal.shorten _ _ _ _ _ _ _ index run)).
 pose(last:=ArithmeticApplicationHistoryGuard.prefix G p n y end0 i pm suffix fires).
 eapply or_elim;[exact choice|apply false_elim|apply here].
 eapply imp_elim;[eapply ArithmeticFusedOccurrenceCopySpineClosed.no_lambda|apply under;exact last].
 eapply(ArithmeticFusedBinderInertHistory.suffix _ p n uf end0 len H cap len uf);
 [apply under;exact pm|apply under;exact room|apply under;exact path|apply reflexive|apply under;exact first|apply here].
Qed.

Theorem both G X e w n D A B g f x L R o uf ux bl br U V ca a cb b p end0 len H i y
 (M:=checker e)(depth:e 1=Succ n)(mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))
 (rt:derives G(recpt(obs X)n(e 3)(e 2)D A B g))(number:derives G(num(obs X)g(e 24)))(room:derives G(Le(e 6)(e 25)))
 (ct:derives G(chart X(e 0)))(cc:derives G(cm(box e)))
 (fr:frame G X(e 0)(e 1)(e 2)(box e)(e 3)(e 4)(e 5)f x(pi L R)o uf ux bl br)
 (pm:derives G(pass p))(space:derives G(Le(radius p)(e 25)))(path:derives G(hist(p 0)(p 5)n uf end0 len H))
 (index:derives G(Le i len))(at_y:derives G(digit H(Succ(p 0))i y))(fires:derives G(lam y))
 (ret:derives G(Eq(o 1)(pi U V)))(after:derives G(grades(obs X)(e 1)(e 2)L R ca a cb b))(ih:derives G(prior M(e 24))):
 derives G(And(ranks(o 3)(o 5)(e 24))(grades M(Succ(e 1))(xt(e 2)(o 0))U V ca a cb b)).
Proof.
 pose(choice:=operator G X e w n D A B g f x(pi L R)o uf ux bl br depth mx mm sq paid rt number room ct cc fr).
 pose(price:=at_digit G p n uf end0 len H i y(e 25)_ pm space path index at_y fires choice).
 pose(src:=ArithmeticFusedOccurrenceCopySpineFrame.original _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr).
 pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G (obs X) M (and_left _ _ _ mx)mm(ArithmeticFusedRetainedSelectedDomain.covers G (obs X) M w sq paid)).
 pose(cost:=and_left _ _ _ (ArithmeticFusedSpineCapturedPrice.propagate G X M(e 24)(e 1)(e 2)f x(pi L R)o mm incl src price)).
 apply and_intro;[exact cost|exact(ArithmeticFusedSpineDependentFormation.both G X M w(e 1)(e 2)f x L R o U V ca a cb b(e 24)
   mx mm sq paid src ret after ih(and_left _ _ _ cost))].
Qed.
End ArithmeticFusedSpineFiringFormation.
Print Assumptions ArithmeticFusedSpineFiringFormation.both.
