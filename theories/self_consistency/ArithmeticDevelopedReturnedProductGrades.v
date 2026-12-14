(** The return row itself pays for both comparisons between its source
    classifier and the normal product read at the physical operand. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticRankedLookupInterfaces ArithmeticFusedMarkedCalleeGrades ArithmeticFusedCalleeProductRead ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationRootProduct
 ArithmeticCapturedLowerEntry ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticCapturedDependentApplication ArithmeticBetaProductTyping ArithmeticBinaryConstructors
 ArithmeticFusedZeroHead ArithmeticRankStampNodes ArithmeticSourceSubstitutionReadbackPrice ArithmeticDiscreteOrder ArithmeticDevelopedLowerSortReturn ArithmeticTypedSourceProductTyping
 ArithmeticFusedCompactVariableOrigin ArithmeticFactTransport ArithmeticFusedSymbolicFreshLookup ArithmeticArgumentPruning ArithmeticFusedReturnGradeInduction ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticParallelPassBounds ArithmeticCapturedLiteralEntry ArithmeticWorkerBodyLabelledLambda.
Module ArithmeticDevelopedReturnedProductGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation formed:=ArithmeticFusedCalleeProductRead.formed.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior. Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Lemma in_checker G P Y n D U V c cv a i b j
 (mp:derives G(conditions P))(my:derives G(conditions Y))(term0:derives G(typed P n D(pi U V)(srt c)))(number:derives G(num P c cv))
 (seen:derives G(grades Y n D U V a i b j)):derives G(grades P n D U V a i b j).
Proof.
 eapply(ArithmeticBetaProductTyping.at_sort G P n D U V(srt c)c cv _ mp(and_right _ _ _ term0)(and_left _ _ _ term0)(eq_reflexivity _ _)number).
 intros J f ca da cb db m data;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose(P1:=rename_parameters f P);pose(Y1:=rename_parameters f Y).
 assert(local0:derives J(grades P1(rn f n)(rn f D)(rn f U)(rn f V)ca da cb db))by(apply and_intro;apply and_intro;field data).
 pose proof(m _ seen)as actual;rewrite ArithmeticRankedLookupInterfaces.grades_ren in actual.
 pose(cp:=ltac:(lift m mp conditions_rename):derives J(conditions P1)).
 pose(cy:=ltac:(lift m my conditions_rename):derives J(conditions Y1)).
 pose(both:=ArithmeticFusedPathDeclarationRootProduct.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ cy)(ArithmeticTypedSourceTransfer.joint _ _ cp)actual local0).
 apply and_intro;eapply ArithmeticFusedMarkedCalleeGrades.identify_sort;[exact cy|exact cp|exact(and_left _ _ _ actual)|exact(and_left _ _ _ local0)|exact(and_left _ _ _ both)|
 exact cy|exact cp|exact(and_right _ _ _ actual)|exact(and_right _ _ _ local0)|exact(and_right _ _ _ both)].
Qed.
Lemma product_at G K n D t U V c (decl:derives G(typed K n D t(srt c)))(shape:derives G(Eq t(pi U V))):
 derives G(typed K n D(pi U V)(srt c)).
Proof. apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ decl)| |exact(and_right _ _ _ decl)];eqs. Qed.
Lemma formation G M n D U V a i b j (mm:derives G(conditions M))(r:derives G(grades M n D U V a i b j))(normal:derives G(nf M n(pi U V))):
 derives G(formed M n D U V a i b j).
Proof.
 pose(children:=ArithmeticTypedSourceProductTyping.normal_children _ _ _ _ _ mm normal).
 unfold formed;repeat first[field(and_left _ _ _ r)|field(and_right _ _ _ r)|field children|apply and_intro].
Qed.

(** The two product endpoints may have independent sort observations.
    The classifier read carries all the computational information needed
    for the grade comparison. *)
Definition classifier K (s:nat->term) raw script ct jt:=
 And(typed K(s 0)(s 1)(s 2)(s 3))
 (And(typed K(s 0)(s 1)(s 3)(srt(s 7)))(And(num K(s 7)(s 8))
 (And(typed K(Succ(s 0))(xt(s 1)(s 3))(s 4)(srt(s 9)))(And(num K(s 9)(s 10))
 (And(typed K(s 0)(s 1)(s 6)(srt ct))(And(num K ct jt)(row K(s 0)Zero(s 2)(s 4)raw script(s 6)))))))).
Lemma classifier_ren K s raw script ct jt f:rename_formula f(classifier K s raw script ct jt)=
 classifier(rename_parameters f K)(ArithmeticParallelPassBounds.acted f s)(rn f raw)(rn f script)(rn f ct)(rn f jt).
Proof. unfold classifier,num;cbn[rename_formula];rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticArgumentPruning.unary_rename,
 ArithmeticBinaryConstructors.binary_rename,!ArithmeticCheckerFacts.fact_rename,ArithmeticCapturedBinderRows.row_ren;reflexivity. Qed.
Lemma of_lower G K s t x h y script(entry:derives G(lower K s t x h y script)):
 derives G(classifier K s y script(s 9)(s 10)).
Proof. unfold classifier;repeat first[field entry|apply and_intro]. Qed.
Theorem at_classifier G K M Y Z v s y script ct jt U V L H ca i cb j da di db dj parent
 (mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))(mz:derives G(conditions Z))
 (km:derives G(inc K M))(fit:derives G(size K v))(paid:derives G(funds v M))
 (entry:derives G(classifier K s y script ct jt))(src:derives G(Eq(s 4)(pi U V)))(out:derives G(Eq(s 6)(pi L H)))
 (earlier:derives G(grades Y(Succ(s 0))(xt(s 1)(s 3))U V ca i cb j))(later:derives G(grades Z(s 0)(s 1)L H da di db dj))
 (ih:ArithmeticDevelopedLowerSortReturn.witness G M parent)(strict:derives G(Le(Succ(s 8))parent)):derives G(And(Eq i di)(Eq j dj)).
Proof.
 assert(before0:derives G(typed K(Succ(s 0))(xt(s 1)(s 3))(s 4)(srt(s 9))))by field entry.
 assert(after0:derives G(typed K(s 0)(s 1)(s 6)(srt ct)))by field entry.
 assert(number:derives G(num K(s 9)(s 10)))by field entry.
 assert(final_number:derives G(num K ct jt))by field entry.
 pose(before:=product_at _ _ _ _ _ _ _ _ before0 src). pose(after:=product_at _ _ _ _ _ _ _ _ after0 out).
 pose(g1:=in_checker _ _ _ _ _ _ _ _ _ _ _ _ _ mk my before number earlier).
 pose(g2:=in_checker _ _ _ _ _ _ _ _ _ _ _ _ _ mk mz after final_number later).
 pose(pre:=ArithmeticCapturedDependentApplication.typed_up _ _ _ _ _ _ _ km before).
 pose(post:=ArithmeticCapturedDependentApplication.typed_up _ _ _ _ _ _ _ km after).
 pose(left:=formation _ _ _ _ _ _ _ _ _ _ mm(ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ km g1)(and_right _ _ _ pre)).
 pose(right:=formation _ _ _ _ _ _ _ _ _ _ mm(ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ km g2)(and_right _ _ _ post)).
 assert(ann:derives G(typed K(s 0)(s 1)(s 3)(srt(s 7))))by field entry.
 pose(ann1:=ArithmeticCapturedDependentApplication.typed_up _ _ _ _ _ _ _ km ann).
 assert(arg:derives G(typed K(s 0)(s 1)(s 2)(s 3)))by field entry.
 assert(read0:derives G(row K(s 0)Zero(s 2)(s 4)y script(s 6)))by field entry.
 assert(read1:derives G(row K(s 0)Zero(s 2)(pi U V)y script(pi L H))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ read0)| |exact(and_right _ _ _ read0)];eqs. }
 pose(budget:=fun p=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ p(and_left _ _ _ arg))(and_right _ _ _ fit)).
 pose(receipts:=fun p=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ p(and_right _ _ _ read1))(and_right _ _ _ fit)).
 assert(price:forall c k,derives G(num K c k)->derives G(Le k v)).
 { intros c k value;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 1 value)|exact(and_left _ _ _ fit)]. }
 eapply(ArithmeticFusedCalleeProductRead.price_using G M v(s 0)(s 1)(s 2)(s 3)(s 7)(s 8)U V L H y script ca i cb j da di db dj parent mm paid).
 - intros [|[|[|[|[|[|[|[|[|[|[|[|p]]]]]]]]]]]].
   + exact(budget 0).
   + exact(budget 1).
   + exact(budget 2).
   + exact(budget 3).
   + eapply transitive;[exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ before))|exact(and_right _ _ _ fit)].
   + exact(receipts 3).
   + exact(receipts 1).
   + exact(receipts 2).
   + eapply price;exact(and_right _ _ _ (and_left _ _ _ g1)).
   + eapply price;exact(and_right _ _ _ (and_left _ _ _ g2)).
   + eapply price;exact(and_right _ _ _ (and_right _ _ _ g1)).
   + eapply price;exact(and_right _ _ _ (and_right _ _ _ g2)).
   + destruct p;apply zero.
 - apply and_intro;[exact(and_left _ _ _ ann1)|eapply(ArithmeticTypedSourceTransfer.numeric G K M Natural _ km);field entry].
 - exact(and_right _ _ _ ann1).
 - exact(ArithmeticCapturedDependentApplication.typed_up _ _ _ _ _ _ _ km arg).
 - exact left.
 - exact right.
 - exact(ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ km read1).
 - exact ih.
 - exact strict.
Qed.
Theorem at_row G K M N Y Z v s t x h y script U V L H ca i cb j da di db dj parent
 (mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))(mz:derives G(conditions Z))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K v))(paid:derives G(funds v M))
 (entry:derives G(lower K s t x h y script))(src:derives G(Eq(s 4)(pi U V)))(out:derives G(Eq(s 6)(pi L H)))
 (earlier:derives G(grades Y(Succ(s 0))(xt(s 1)(s 3))U V ca i cb j))(later:derives G(grades Z(s 0)(s 1)L H da di db dj))
 (ih:derives G(prior M N parent))(strict:derives G(Le(Succ(s 8))parent)):derives G(And(Eq i di)(Eq j dj)).
Proof.
 exact(at_classifier G K M Y Z v s y script(s 9)(s 10)U V L H ca i cb j da di db dj parent mk mm my mz km fit paid
  (of_lower _ _ _ _ _ _ _ _ entry)src out earlier later(ArithmeticDevelopedLowerSortReturn.ByReturn N mn ih)strict).
Qed.
End ArithmeticDevelopedReturnedProductGrades.
Print Assumptions ArithmeticDevelopedReturnedProductGrades.at_row.
