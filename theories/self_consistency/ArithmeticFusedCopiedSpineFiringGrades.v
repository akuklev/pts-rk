(** A lambda at any physical digit rules out the retained variable head.
    At a proper operator the original dependent formation then follows
    from the strict predecessor at that very application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticApplicationHistoryGuard ArithmeticNormalHistorySyntax
 ArithmeticNormalHistoryTraversal ArithmeticLambdaWorkerProfile ArithmeticFusedBinderInertHistory ArithmeticFusedOccurrenceCopySpineClosed ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticBoundedDigits ArithmeticDigitBounds ArithmeticTypedProductGrades ArithmeticFusedCopiedSpineBounds ArithmeticFusedCopiedSpineGrade
 ArithmeticFusedCopiedSpineGradeFlow ArithmeticFusedOccurrenceCopySpineFold ArithmeticFusedOccurrenceCopySpineFoldSyntax ArithmeticFusedOccurrenceCopySpineFrame
 ArithmeticFusedSpineDependentFormation ArithmeticFusedSortGradeInduction ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMarkTable
 ArithmeticOccurrenceCopyDescent ArithmeticFusedPathDeclarationSquarePrice ArithmeticRankedLookupInterfaces ArithmeticFusedCopiedSpinePrefixGrades
 ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades ArithmeticTypedOffsetPrefix ArithmeticFusedSpineProductFormation ArithmeticFusedMarkedCallerReturn ArithmeticDiscreteOrder.
Module ArithmeticFusedCopiedSpineFiringGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation carrier:=ArithmeticFusedCopiedSpineGrade.carrier. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation bd:=ArithmeticTypedProductGrades.bounds. Local Abbreviation anchor:=ArithmeticFusedCopiedSpineBounds.anchor.
Local Abbreviation node:=ArithmeticFusedOccurrenceCopySpineFold.node. Local Abbreviation box:=ArithmeticFusedOccurrenceCopySpineFoldSyntax.box.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.

Lemma at_digit G p n u z len H i y B goal (pm:derives G(frame p))(room:derives G(Le(radius p)B))
 (history:derives G(hist(p 0)(p 5)n u z len H))(index:derives G(Le i len))(actual:derives G(digit H(Succ(p 0))i y))
 (fires:derives G(lam y))(alternatives:derives G(Or(inert B u)goal)):derives G goal.
Proof.
 pose(first:=ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ history).
 pose(last:=ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ history).
 pose(run:=ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ history).
 pose(path:=ArithmeticLambdaWorkerProfile.trim G(p 0)(p 5)n H i y z(transitive _ _ _ _ index(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ history))
   last actual(ArithmeticNormalHistoryTraversal.shorten _ _ _ _ _ _ _ index run)).
 pose(end_lam:=ArithmeticApplicationHistoryGuard.prefix G p n y z i pm path fires).
 eapply or_elim;[exact alternatives|apply false_elim|apply here].
 eapply imp_elim;[eapply ArithmeticFusedOccurrenceCopySpineClosed.no_lambda|apply under;exact end_lam].
 eapply(ArithmeticFusedBinderInertHistory.suffix _ p n u z len H B len u);
   [apply under;exact pm|apply under;exact room|apply under;exact history|apply reflexive|apply under;exact first|apply here].
Qed.

Theorem formed G X e M v f x L H o uf ux bl br U V ca av cb bv p n z len script i y
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (fr:node G X e f x(pi L H)o uf ux bl br)(shape:derives G(Eq(o 1)(pi U V)))
 (caller:derives G(grades(obs X)(e 1)(e 2)L H ca av cb bv))(ih:derives G(prior M(e 20)))
 (choice:derives G(Or(inert(carrier e)(app uf ux))(bd(o 3)(o 5)(e 20))))
 (pm:derives G(frame p))(room:derives G(Le(radius p)(carrier e)))
 (history:derives G(hist(p 0)(p 5)n(app uf ux)z len script))(index:derives G(Le i len))(actual:derives G(digit script(Succ(p 0))i y))
 (fires:derives G(lam y)):derives G(grades M(Succ(e 1))(xt(e 2)(o 0))U V ca av cb bv).
Proof.
 pose(cost:=at_digit G p n(app uf ux)z len script i y(carrier e)_ pm room history index actual fires choice).
 destruct fr as [src fn arg left right parent copied].
 exact(ArithmeticFusedSpineDependentFormation.both G X M v(e 1)(e 2)f x L H o U V ca av cb bv(e 20)mx mm sq paid src shape caller ih(and_left _ _ _ cost)).
Qed.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation prefixes:=ArithmeticSelectedStampWitness.prefixes.
Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Definition observed (whole:bool) uf ux:=if whole then app uf ux else uf.

Theorem at_original G X e q body U V l h r b f x T o uf ux bl br (whole:bool) p n z len H i y
 (mx:derives G(ready X))(input:derives G(ArithmeticLambdaCallOrigin.input X q body))
 (origin:derives G(ArithmeticLambdaCallOrigin.origin X q body U V l h r b))
 (pref:derives G(pre(prefixes X)(Succ(q 0))(ctx q)(e 3)(e 2)))(age:derives G(Eq(Add(Succ(q 0))(e 3))(e 1)))
 (ct:derives G(chart X(e 0)))(machine:derives G(cm(box e)))(fr:node G X e f x T o uf ux bl br)
 (pm:derives G(frame p))(history:derives G(hist(p 0)(p 5)n(observed whole uf ux)z len H))
 (index:derives G(Le i len))(actual:derives G(digit H(Succ(p 0))i y))(fires:derives G(lam y)):derives G(bd(o 3)(o 5)(q 5)).
Proof.
 pose(cost:=ArithmeticFusedCopiedSpinePrefixGrades.lambda_cost _ _ _ _ mx input).
 eapply(at_digit G p n(observed whole uf ux)z len H i y(Add(e 6)(radius p))_ pm(ArithmeticDigitBounds.extend_left _ _ _)history index actual fires).
 destruct whole;[eapply ArithmeticFusedCopiedSpinePrefixGrades.at_prefix|eapply ArithmeticFusedCopiedSpinePrefixGrades.operator_at_prefix];
   [exact mx|exact(and_left _ _ _ origin)|exact cost|exact pref|exact age|exact ct|exact machine|exact fr|
    exact mx|exact(and_left _ _ _ origin)|exact cost|exact pref|exact age|exact ct|exact machine|exact fr].
Qed.

Theorem at_callee G X e q body U V l h r b f x L H o uf ux bl br (whole:bool) p n z len script i y M v A B ca av cb bv
 (mx:derives G(ready X))(input:derives G(ArithmeticLambdaCallOrigin.input X q body))
 (origin:derives G(ArithmeticLambdaCallOrigin.origin X q body U V l h r b))
 (pref:derives G(pre(prefixes X)(Succ(q 0))(ctx q)(e 3)(e 2)))(age:derives G(Eq(Add(Succ(q 0))(e 3))(e 1)))
 (ct:derives G(chart X(e 0)))(machine:derives G(cm(box e)))(fr:node G X e f x(pi L H)o uf ux bl br)
 (pm:derives G(frame p))(history:derives G(hist(p 0)(p 5)n(observed whole uf ux)z len script))
 (index:derives G(Le i len))(actual:derives G(digit script(Succ(p 0))i y))(fires:derives G(lam y))
 (mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (shape:derives G(Eq(o 1)(pi A B)))(caller:derives G(grades(obs X)(e 1)(e 2)L H ca av cb bv))(ih:derives G(prior M(q 5))):
 derives G(grades M(Succ(e 1))(xt(e 2)(o 0))A B ca av cb bv).
Proof.
 pose(cost:=at_original G X e q body U V l h r b f x(pi L H)o uf ux bl br whole p n z len script i y mx input origin pref age ct machine fr pm history index actual fires).
 destruct fr as [src fn arg left right parent copied].
 exact(ArithmeticFusedSpineDependentFormation.both G X M v(e 1)(e 2)f x L H o A B ca av cb bv(q 5)mx mm sq paid src shape caller ih(and_left _ _ _ cost)).
Qed.

Theorem at_two G X e q body U V l h r b f x L H o uf ux bl br (whole:bool) p n z len script i y M A B ca av cb bv
 (mx:derives G(ready X))(input:derives G(ArithmeticLambdaCallOrigin.input X q body))
 (origin:derives G(ArithmeticLambdaCallOrigin.origin X q body U V l h r b))
 (pref:derives G(pre(prefixes X)(Succ(q 0))(ctx q)(e 3)(e 2)))(age:derives G(Eq(Add(Succ(q 0))(e 3))(e 1)))
 (ct:derives G(chart X(e 0)))(machine:derives G(cm(box e)))(fr:node G X e f x(pi L H)o uf ux bl br)
 (pm:derives G(frame p))(history:derives G(hist(p 0)(p 5)n(observed whole uf ux)z len script))
 (index:derives G(Le i len))(actual:derives G(digit script(Succ(p 0))i y))(fires:derives G(lam y))
 (mm:derives G(conditions M))(space:derives G(ArithmeticFusedMarkedCallerReturn.covers M(obs X)))
 (shape:derives G(Eq(o 1)(pi A B)))(caller:derives G(grades(obs X)(e 1)(e 2)L H ca av cb bv))(low:derives G(Le(q 5)(Succ(Succ Zero)))):
 derives G(grades M(Succ(e 1))(xt(e 2)(o 0))A B ca av cb bv).
Proof.
 pose(cost:=at_original G X e q body U V l h r b f x(pi L H)o uf ux bl br whole p n z len script i y mx input origin pref age ct machine fr pm history index actual fires).
 destruct fr as [src fn arg left right parent copied].
 assert(safe:derives G(ArithmeticFusedSpineProductFormation.allowed x(o 3))).
 { apply imp_intro,under,ArithmeticDiscreteOrder.reflects;eapply transitive;[exact(and_left _ _ _ cost)|exact low]. }
 exact(ArithmeticFusedSpineProductFormation.certify G X M(e 1)(e 2)f x L H o A B ca av cb bv mx mm space src shape safe caller).
Qed.
End ArithmeticFusedCopiedSpineFiringGrades.
Print Assumptions ArithmeticFusedCopiedSpineFiringGrades.at_digit.
Print Assumptions ArithmeticFusedCopiedSpineFiringGrades.formed.
Print Assumptions ArithmeticFusedCopiedSpineFiringGrades.at_original.
Print Assumptions ArithmeticFusedCopiedSpineFiringGrades.at_callee.
Print Assumptions ArithmeticFusedCopiedSpineFiringGrades.at_two.
