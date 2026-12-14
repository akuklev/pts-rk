(** Reconstruct the component types in the comparison checker from the
    original application typing in the smaller source checker. The signed
    observer may already occupy the whole comparison checker. Only the
    original source bounds enter the resource estimate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer ArithmeticTypedSourceProductTyping ArithmeticGreedyClassifierGrades ArithmeticTypedSourcePackets
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedMarkedCalleeGrades ArithmeticFusedMarkedCallerReturn ArithmeticFusedRetainedSelectedDomain
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationRootProduct ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampSupply ArithmeticSelectedDeclarationHead ArithmeticFusedSpineDependentFormation ArithmeticFusedSortGradeInduction
 ArithmeticBetaProductTyping ArithmeticTypingFunctionality ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticNormalizedApplicationOrigin ArithmeticSourceModelWitnesses.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedCompactDependentFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation app:=(binary TApp). Local Abbreviation srt:=(unary TSort).
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation ren:=ArithmeticSelectedStampWitness.ren. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma at_prices_using G X M w n D f y L H o A U V level k ca i cb j da a db b rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))
 (source:derives G(orig X n D f y(pi L H)o))(fn:derives G(ty M n D f(pi A(pi U V))))(domain:derives G(sorted M n D A level k))
 (observed:derives G(grades M n D L H ca i cb j))(local0:derives G(grades(obs X)n D L H da a db b))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(low:derives G(Le(Succ k)rank)):
 derives G(grades M(Succ n)(xt D A)U V ca i cb j).
Proof.
 pose(Q:=obs X). pose(mq:=and_left _ _ _ mx). pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M w sq paid)).
 pose(terms:=and_left _ _ _ (and_right _ _ _ source)).
 pose(op:=ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing [n;D;f;pi(o 0)(o 1)]incl(and_left _ _ _ terms)).
 pose(eq:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ mm)(normal_model _ _ mm)op fn).
 pose(ea:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq). pose(ev:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq).
 assert(old:derives G(sorted Q n D(o 0)(o 2)(o 3)))by(apply and_intro;field terms).
 pose(id:=ArithmeticGreedyClassifierGrades.agree _ _ _ _ _ _ _ _ _ _ _ mq mm ea old domain).
 pose(sm:=left_equality _ _ _ _ (successor _ _ _ (symmetry _ _ _ id))low).
 pose(both:=ArithmeticFusedSpineDependentFormation.both_using G X M w n D f y L H o U V da a db b rank mx mm sq paid source ev local0 ih sm).
 pose(same:=ArithmeticFusedPathDeclarationRootProduct.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ mm)
     (ArithmeticTypedSourceTransfer.joint _ _ mq)observed local0).
 pose(left:=ArithmeticFusedMarkedCalleeGrades.identify_sort _ _ _ _ _ _ _ _ _ _ _ _ _ mm mm(and_left _ _ _ observed)(and_left _ _ _ both)(and_left _ _ _ same)).
 pose(right:=ArithmeticFusedMarkedCalleeGrades.identify_sort _ _ _ _ _ _ _ _ _ _ _ _ _ mm mm(and_right _ _ _ observed)(and_right _ _ _ both)(and_right _ _ _ same)).
 pose(ctx:=ArithmeticBinaryConstructors.binary_equal G GExtend D(o 0)D A(eq_reflexivity _ _)ea).
 apply and_intro;apply and_intro;[|exact(and_right _ _ _ left)| |exact(and_right _ _ _ right)].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ left)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ right)];repeat first[split|exact tt|apply eq_reflexivity|apply ArithmeticBinaryConstructors.binary_equal;[exact ctx|apply eq_reflexivity]].
Qed.
Lemma at_prices G X M w n D f y L H o A U V level k ca i cb j da a db b rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))
 (source:derives G(orig X n D f y(pi L H)o))(fn:derives G(ty M n D f(pi A(pi U V))))(domain:derives G(sorted M n D A level k))
 (observed:derives G(grades M n D L H ca i cb j))(local0:derives G(grades(obs X)n D L H da a db b))
 (ih:derives G(prior M rank))(low:derives G(Le(Succ k)rank)):
 derives G(grades M(Succ n)(xt D A)U V ca i cb j).
Proof. eapply(at_prices_using G X M w n D f y L H o A U V level k ca i cb j da a db b rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

Lemma at_origin_using G X M w n D f y L H o A U V level k ca i cb j rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))
 (source:derives G(orig X n D f y(pi L H)o))(fn:derives G(ty M n D f(pi A(pi U V))))(domain:derives G(sorted M n D A level k))
 (observed:derives G(grades M n D L H ca i cb j))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(low:derives G(Le(Succ k)rank)):
 derives G(grades M(Succ n)(xt D A)U V ca i cb j).
Proof.
 pose(Q:=obs X). pose(terms:=and_left _ _ _ (and_right _ _ _ source)).
 eapply(ArithmeticBetaProductTyping.at_sort G Q n D L H(srt(o 4))(o 4)(o 5)_ (and_left _ _ _ mx)ltac:(field terms)ltac:(field terms)(eq_reflexivity _ _)ltac:(field terms)).
 intros J h da a db b m comps;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(m _ fn)as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in op.
 eapply(at_prices_using J(ren h X)(rename_parameters h M)(rn h w)(rn h n)(rn h D)(rn h f)(rn h y)(rn h L)(rn h H)
    (fun t=>rn h(o t))(rn h A)(rn h U)(rn h V)(rn h level)(rn h k)(rn h ca)(rn h i)(rn h cb)(rn h j)da a db b(rn h rank)).
 all:try first[lift m mx ArithmeticSelectedStampLeaves.ready_ren|lift m mm conditions_rename|lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
   lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren|exact src|exact op|lift m domain ArithmeticWorkerBodyLabelledLambda.sorted_rename|
   lift m observed ArithmeticRankedLookupInterfaces.grades_ren|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih)|exact(m _ low)].
 apply and_intro;apply and_intro;field comps.
Qed.
Lemma at_origin G X M w n D f y L H o A U V level k ca i cb j rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)w))(paid:derives G(funds w M))
 (source:derives G(orig X n D f y(pi L H)o))(fn:derives G(ty M n D f(pi A(pi U V))))(domain:derives G(sorted M n D A level k))
 (observed:derives G(grades M n D L H ca i cb j))(ih:derives G(prior M rank))(low:derives G(Le(Succ k)rank)):
 derives G(grades M(Succ n)(xt D A)U V ca i cb j).
Proof. eapply(at_origin_using G X M w n D f y L H o A U V level k ca i cb j rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.

Theorem from_typing_using G Q M w n D f y L H A U V level k ca i cb j rank
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(sq:derives G(size Q w))(paid:derives G(funds w M))
 (normal:derives G(nf Q n(app f y)))(source:derives G(ty Q n D(app f y)(pi L H)))
 (fn:derives G(ty M n D f(pi A(pi U V))))(domain:derives G(sorted M n D A level k))
 (observed:derives G(grades M n D L H ca i cb j))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(low:derives G(Le(Succ k)rank)):
 derives G(grades M(Succ n)(xt D A)U V ca i cb j).
Proof.
 eapply(ArithmeticSelectedStampSupply.supply G Q _ mq);intros J h S1 F Z H0 R m X mx input space tbl.
 rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename.
 pose(Y:=ArithmeticSelectedStampWitness.Settings X F Z H0 R).
 pose proof(m _ source)as app0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in app0.
 pose proof(m _ normal)as na;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in na.
 pose proof(m _ fn)as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in op.
 pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters h M))).
 pose(sq1:=ltac:(lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren):derives J(size X(rn h w))).
 pose(pd1:=ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren):derives J(funds(rn h w)(rename_parameters h M))).
 pose(d1:=ltac:(lift m domain ArithmeticWorkerBodyLabelledLambda.sorted_rename):derives J(sorted(rename_parameters h M)(rn h n)(rn h D)(rn h A)(rn h level)(rn h k))).
 pose(af:=ltac:(lift m observed ArithmeticRankedLookupInterfaces.grades_ren):derives J(grades(rename_parameters h M)(rn h n)(rn h D)(rn h L)(rn h H)(rn h ca)(rn h i)(rn h cb)(rn h j))).
 pose(ih1:=ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m ih).
 eapply(ArithmeticOriginalApplicationOccurrences.original J Y S1(rn h n)(rn h D)(rn h f)(rn h y)(pi(rn h L)(rn h H))_ mx input na app0).
 intros K z o more src;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(more _ op)as op2;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in op2.
 eapply(at_origin_using K(ren z Y)(rename_parameters z(rename_parameters h M))(rn z(rn h w))(rn z(rn h n))(rn z(rn h D))(rn z(rn h f))(rn z(rn h y))
 (rn z(rn h L))(rn z(rn h H))o(rn z(rn h A))(rn z(rn h U))(rn z(rn h V))(rn z(rn h level))(rn z(rn h k))
 (rn z(rn h ca))(rn z(rn h i))(rn z(rn h cb))(rn z(rn h j))(rn z(rn h rank))).
 all:first[lift more mx ArithmeticSelectedStampLeaves.ready_ren|lift more mm1 conditions_rename|lift more sq1 ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
  lift more pd1 ArithmeticFusedPathDeclarationSquarePrice.radius_ren|exact src|exact op2|lift more d1 ArithmeticWorkerBodyLabelledLambda.sorted_rename|
  lift more af ArithmeticRankedLookupInterfaces.grades_ren|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih1)|exact(more _ (m _ low))].
Qed.
Theorem from_typing G Q M w n D f y L H A U V level k ca i cb j rank
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(sq:derives G(size Q w))(paid:derives G(funds w M))
 (normal:derives G(nf Q n(app f y)))(source:derives G(ty Q n D(app f y)(pi L H)))
 (fn:derives G(ty M n D f(pi A(pi U V))))(domain:derives G(sorted M n D A level k))
 (observed:derives G(grades M n D L H ca i cb j))(ih:derives G(prior M rank))(low:derives G(Le(Succ k)rank)):
 derives G(grades M(Succ n)(xt D A)U V ca i cb j).
Proof. eapply(from_typing_using G Q M w n D f y L H A U V level k ca i cb j rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
End ArithmeticFusedCompactDependentFormation.
Print Assumptions ArithmeticFusedCompactDependentFormation.from_typing.
Print Assumptions ArithmeticFusedCompactDependentFormation.from_typing_using.
