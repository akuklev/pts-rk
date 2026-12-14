(** Price a retained lambda at an ordinary marked beta. The actual ranked
    operator supplies both the strict predecessor and its physical body row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformLambdaView
 ArithmeticRankedRedexProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticStampCopyProgram ArithmeticFusedOccurrenceCopyTransport
 ArithmeticDevelopedRawRetainedReturn ArithmeticDevelopedReturnedBinderProduct ArithmeticDevelopedReturnedBinderOrigin ArithmeticDevelopedReturnedBinderGrades
 ArithmeticDevelopedSignedLowerCallee ArithmeticDevelopedRegisteredOperator ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedReturnGradeInduction ArithmeticSelectedLambdaComparison
 ArithmeticSelectedStampWitness ArithmeticRankedRedexCases ArithmeticFusedOccurrenceCopyInterface ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry
 ArithmeticRankedLookupInterfaces ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticPairDeductions ArithmeticCallSyntax
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticWorkerBodyLabelledLambda ArithmeticTypedEnvironmentSyntax ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticParallelPassBounds ArithmeticLiftedPassFunctionality ArithmeticSourceModelWitnesses
 ArithmeticDevelopedLowerSortReturn ArithmeticRankedOccurrenceInduction ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedReturnedProductGrades ArithmeticFusedOccurrenceCopyHead ArithmeticLiftedPassConstructors.
Module ArithmeticDevelopedRawLowerReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation scope p n t:=(ArithmeticCheckerFacts.fact(p 3)(Succ(p 1))Scope[n;t]).
Local Abbreviation part:=ArithmeticUniformLambdaView.parts. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation edge:=ArithmeticLiftedPassCases.observations. Local Abbreviation stamp:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation read p:=(ArithmeticFusedOccurrenceCopyInterface.reading(ArithmeticUniformRankedNodes.pars p)).
Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation past:=ArithmeticFusedReturnGradeInduction.prior. Local Abbreviation cal:=ArithmeticDevelopedReturnedBinderGrades.calibrated.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Lemma input_below G p d n A body root price a b gh fh
 (mp:derives G(bank p))(physical:derives G(row p d n(lam A body)(ArithmeticRankedRedexProgram.binder_stamp root price a b)gh fh)):
 derives G(Le(Succ price)gh).
Proof.
 eapply(ArithmeticUniformLambdaView.observe G p d n A body _ gh fh _ mp physical).
 intros J f al bl ag bg k ah bh more view.
 pose proof(and_left _ _ _ view)as eq0;unfold ArithmeticRankedRedexProgram.binder_stamp in eq0;rewrite !ArithmeticCallSyntax.pair_rename in eq0.
 pose(e:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ eq0)).
 eapply ArithmeticOrderDeductions.left_equality;[apply successor,symmetry;exact e|field view].
Qed.
Lemma realize G p d n t l g h A b i j (mp:derives G(bank p))(entry:derives G(row p d n t l g h))
 (head:derives G(Eq t(lam A b)))(price:cal G p n t l i j):derives G(read p n t l i j).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyTransport.destination G p d n t l g h A b _ mp entry head).
 intros J f u v more seen;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose(paid:=price J f u v more seen).
 eapply ArithmeticDevelopedReturnedBinderOrigin.regrade;[exact seen|apply symmetry;exact(and_left _ _ _ paid)|apply symmetry;exact(and_right _ _ _ paid)].
Qed.
Local Abbreviation classifier:=ArithmeticDevelopedReturnedProductGrades.classifier.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation xt:=(binary GExtend).
Lemma at_view_basis G X Z K M Y p q grid (v:nat->term) n D U C z T ca i cb j yr script ct jt budget
 d e gh agf outG outF A t B u L H ca0 i0 cb0 j0 al bl ag bg dom ah bh
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(mq:derives G(bank q))(raw:derives G(ArithmeticCheckerFacts.model(grid 3)(grid 2)(Succ(grid 3))))(marks:derives G(ArithmeticStampCopyProgram.model(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (opview:derives G(part p d n(v 7)(v 11)(stamp beta v)gh al bl ag bg dom ah bh))
 (arg:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))(step:derives G(edge grid beta v))(out:derives G(row q e n(v 12)(v 13)outG outF))
 (begin0:derives G(Eq(v 11)(lam A t)))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (entry:derives G(classifier K(slots n D z(v 7)C Zero T ca i cb j)yr script ct jt))(body:derives G(ty K(Succ n)(xt D(v 7))(v 11)C))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(ih:ArithmeticDevelopedLowerSortReturn.witness G M gh):
 derives G(read q n(v 12)(v 13)i0 j0).
Proof.
 pose(dom0:=and_left _ _ _ (and_right _ _ _ entry)).
 assert(sorted:derives G(ArithmeticWorkerBodyLabelledLambda.sorted K n D(v 7)ca i))by(apply and_intro;[exact(and_left _ _ _ dom0)|field entry]).
 
 pose(basis:=ArithmeticDevelopedSignedLowerCallee.at_mark G X Z K n D(v 7)(v 11)U(stamp beta v)C ca i(v 14)(v 15)(v 16)(v 17)mx mk signed(eq_reflexivity _ _)sorted body).
 pose(header:=and_left _ _ _ opview).
 pose(grade:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ header)).
 pose(mark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ header)).
 pose(ig:=transitivity _ _ _ _ (and_right _ _ _ basis)grade).
 assert(strict:derives G(Le(Succ i)gh))by(eapply ArithmeticOrderDeductions.left_equality;[apply successor,symmetry;exact ig|field opview]).
 pose(calibrated:=ArithmeticDevelopedReturnedBinderProduct.at_classifier G K M Y X Z p(Succ n)budget(slots n D z(v 7)C Zero T ca i cb j)(v 11)yr script ct jt(v 17)L H ca0 i0 cb0 j0 gh
  mk mm mx my km fit cash entry last after ih strict(and_left _ _ _ signed)model0 mp(and_left _ _ _ basis)).
 pose(br:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ opview))).
 assert(old:derives G(row p d(Succ n)(v 11)(v 17)bg bh)).
 { apply and_intro;[|apply and_intro];eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ br)| |exact(and_left _ _ _ (and_right _ _ _ br))| |exact(and_right _ _ _ (and_right _ _ _ br))];eqs. }
 pose(known:=realize G p d(Succ n)(v 11)(v 17)bg bh A t i0 j0 mp old begin0 calibrated).
 exact(ArithmeticDevelopedRawRetainedReturn.at_operator_view G p q grid v n d e gh agf outG outF A t B u i0 j0 al bl ag bg dom ah bh mp mq raw marks opview arg sc step out begin0 end0 known).
Qed.
Local Ltac binary_up more h:=let a:=fresh in pose proof(more _ h)as a;cbn[rename_formula]in a;rewrite ArithmeticBinaryConstructors.binary_rename in a;exact a.
Local Ltac op_up more h:=let a:=fresh in pose proof(more _ h)as a;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren,ArithmeticBinaryConstructors.binary_rename in a;
 cbn[stamp]in a;unfold ArithmeticRankedRedexProgram.binder_stamp in a;rewrite !ArithmeticCallSyntax.pair_rename in a;exact a.
Lemma at_shape_basis G X Z K M Y p q grid (v:nat->term) n D U C z T ca i cb j yr script ct jt budget
 d e gh agf outG outF B u L H ca0 i0 cb0 j0 al bl ag bg dom ah bh
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(mq:derives G(bank q))(raw:derives G(ArithmeticCheckerFacts.model(grid 3)(grid 2)(Succ(grid 3))))(marks:derives G(ArithmeticStampCopyProgram.model(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (opview:derives G(part p d n(v 7)(v 11)(stamp beta v)gh al bl ag bg dom ah bh))
 (arg:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))(step:derives G(edge grid beta v))(out:derives G(row q e n(v 12)(v 13)outG outF))
 (begin0:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(v 11)))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (entry:derives G(classifier K(slots n D z(v 7)C Zero T ca i cb j)yr script ct jt))(body:derives G(ty K(Succ n)(xt D(v 7))(v 11)C))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(ih:ArithmeticDevelopedLowerSortReturn.witness G M gh):
 derives G(read q n(v 12)(v 13)i0 j0).
Proof.
 eapply(ArithmeticDevelopedRegisteredLeaf.split_head G true(v 11)_ begin0);intros J f A t more shape0.
 rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(more _ opview)as view;rewrite ArithmeticUniformLambdaView.parts_ren in view;
 cbn[stamp]in view;unfold ArithmeticRankedRedexProgram.binder_stamp in view;rewrite !ArithmeticCallSyntax.pair_rename in view.
 eapply(at_view_basis J (rx f X)(rn f Z)(rename_parameters f K)(rename_parameters f M)(rename_parameters f Y)(rr f p)(rr f q)(rr f grid)(rr f v) (rn f n) (rn f D) (rn f U) (rn f C) (rn f z) (rn f T) (rn f ca) (rn f i) (rn f cb) (rn f j) (rn f yr) (rn f script) (rn f ct) (rn f jt) (rn f budget) (rn f d) (rn f e) (rn f gh) (rn f agf)(rn f outG)(rn f outF) A t(rn f B)(rn f u) (rn f L) (rn f H) (rn f ca0) (rn f i0) (rn f cb0) (rn f j0) (rn f al)(rn f bl)(rn f ag)(rn f bg)(rn f dom)(rn f ah)(rn f bh)).
 all:try first[exact view|exact shape0|lift more mx conditions_rename|lift more mk conditions_rename|lift more mm conditions_rename|lift more my conditions_rename|
 lift more km ArithmeticTypedSourceTransfer.includes_rename|
 lift more fit ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren|
 lift more mp ArithmeticUniformStampObservers.models_ren|lift more mq ArithmeticUniformStampObservers.models_ren|lift more raw ArithmeticCheckerFacts.model_rename|
 lift more marks ArithmeticStampCopyProgram.model_rename|lift more arg ArithmeticUniformStampObservers.row_ren|lift more sc ArithmeticCheckerFacts.fact_rename|
 lift more step ArithmeticLiftedPassFunctionality.observations_ren|lift more out ArithmeticUniformStampObservers.row_ren|
 binary_up more end0|op_up more signed|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more model0)|
 lift more entry ArithmeticDevelopedReturnedProductGrades.classifier_ren|solve[pose proof(more _ body)as bt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in bt;exact bt]|binary_up more last|lift more after ArithmeticRankedLookupInterfaces.grades_ren|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih)].
Qed.
Theorem at_classifier G X Z K M Y p q grid (v:nat->term) n D U C z T ca i cb j yr script ct jt budget
 d e gh fh agf outG outF B u L H ca0 i0 cb0 j0
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(mq:derives G(bank q))(raw:derives G(ArithmeticCheckerFacts.model(grid 3)(grid 2)(Succ(grid 3))))(marks:derives G(ArithmeticStampCopyProgram.model(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (operator:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (arg:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))(step:derives G(edge grid beta v))(out:derives G(row q e n(v 12)(v 13)outG outF))
 (begin0:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(v 11)))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (entry:derives G(classifier K(slots n D z(v 7)C Zero T ca i cb j)yr script ct jt))(body:derives G(ty K(Succ n)(xt D(v 7))(v 11)C))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(ih:ArithmeticDevelopedLowerSortReturn.witness G M gh):
 derives G(read q n(v 12)(v 13)i0 j0).
Proof.
 eapply(ArithmeticUniformLambdaView.observe G p d n(v 7)(v 11)(stamp beta v)gh fh _ mp operator).
 intros J f al bl ag bg dom ah bh more view;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 cbn[stamp]in view;unfold ArithmeticRankedRedexProgram.binder_stamp in view;rewrite !ArithmeticCallSyntax.pair_rename in view.
 pose proof(more _ begin0)as shape0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in shape0.
 eapply(at_shape_basis J (rx f X)(rn f Z)(rename_parameters f K)(rename_parameters f M)(rename_parameters f Y)(rr f p)(rr f q)(rr f grid)(rr f v) (rn f n) (rn f D) (rn f U) (rn f C) (rn f z) (rn f T) (rn f ca) (rn f i) (rn f cb) (rn f j) (rn f yr) (rn f script) (rn f ct) (rn f jt) (rn f budget) (rn f d) (rn f e) (rn f gh) (rn f agf)(rn f outG)(rn f outF)(rn f B)(rn f u) (rn f L) (rn f H) (rn f ca0) (rn f i0) (rn f cb0) (rn f j0) al bl ag bg dom ah bh).
 all:try first[exact view|exact shape0|lift more mx conditions_rename|lift more mk conditions_rename|lift more mm conditions_rename|lift more my conditions_rename|
 lift more km ArithmeticTypedSourceTransfer.includes_rename|
 lift more fit ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren|
 lift more mp ArithmeticUniformStampObservers.models_ren|lift more mq ArithmeticUniformStampObservers.models_ren|lift more raw ArithmeticCheckerFacts.model_rename|
 lift more marks ArithmeticStampCopyProgram.model_rename|lift more arg ArithmeticUniformStampObservers.row_ren|lift more sc ArithmeticCheckerFacts.fact_rename|
 lift more step ArithmeticLiftedPassFunctionality.observations_ren|lift more out ArithmeticUniformStampObservers.row_ren|
 binary_up more end0|op_up more signed|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more model0)|
 lift more entry ArithmeticDevelopedReturnedProductGrades.classifier_ren|solve[pose proof(more _ body)as bt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in bt;exact bt]|binary_up more last|lift more after ArithmeticRankedLookupInterfaces.grades_ren|exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih)].
Qed.
Theorem at_view G X Z K M N Y p q grid (v:nat->term) n D U C z T returned ca i cb j xr h yr script budget
 d e gh agf outG outF A t B u L H ca0 i0 cb0 j0 al bl ag bg dom ah bh
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(mq:derives G(bank q))(raw:derives G(ArithmeticCheckerFacts.model(grid 3)(grid 2)(Succ(grid 3))))(marks:derives G(ArithmeticStampCopyProgram.model(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (opview:derives G(part p d n(v 7)(v 11)(stamp beta v)gh al bl ag bg dom ah bh))
 (arg:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))(step:derives G(edge grid beta v))(out:derives G(row q e n(v 12)(v 13)outG outF))
 (begin0:derives G(Eq(v 11)(lam A t)))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (entry:derives G(lower K(slots n D z(v 7)C returned T ca i cb j)(v 11)xr h yr script))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(ih:derives G(past M N gh)):
 derives G(read q n(v 12)(v 13)i0 j0).
Proof.
 pose(used:=ArithmeticDevelopedReturnedProductGrades.of_lower _ _ _ _ _ _ _ _ entry).
 pose(body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))).
 eapply(at_view_basis G X Z K M Y p q grid v n D U C z T ca i cb j yr script cb j budget d e gh agf outG outF A t B u L H ca0 i0 cb0 j0 al bl ag bg dom ah bh);first[assumption|exact(ArithmeticDevelopedLowerSortReturn.ByReturn N mn ih)].
Qed.
Lemma at_shape_view G X Z K M N Y p q grid (v:nat->term) n D U C z T returned ca i cb j xr h yr script budget
 d e gh agf outG outF B u L H ca0 i0 cb0 j0 al bl ag bg dom ah bh
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(mq:derives G(bank q))(raw:derives G(ArithmeticCheckerFacts.model(grid 3)(grid 2)(Succ(grid 3))))(marks:derives G(ArithmeticStampCopyProgram.model(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (opview:derives G(part p d n(v 7)(v 11)(stamp beta v)gh al bl ag bg dom ah bh))
 (arg:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))(step:derives G(edge grid beta v))(out:derives G(row q e n(v 12)(v 13)outG outF))
 (begin0:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(v 11)))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (entry:derives G(lower K(slots n D z(v 7)C returned T ca i cb j)(v 11)xr h yr script))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(ih:derives G(past M N gh)):
 derives G(read q n(v 12)(v 13)i0 j0).
Proof.
 pose(used:=ArithmeticDevelopedReturnedProductGrades.of_lower _ _ _ _ _ _ _ _ entry).
 pose(body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))).
 eapply(at_shape_basis G X Z K M Y p q grid v n D U C z T ca i cb j yr script cb j budget d e gh agf outG outF B u L H ca0 i0 cb0 j0 al bl ag bg dom ah bh);first[assumption|exact(ArithmeticDevelopedLowerSortReturn.ByReturn N mn ih)].
Qed.
Theorem at_application G X Z K M N Y p q grid (v:nat->term) n D U C z T returned ca i cb j xr h yr script budget
 d e gh fh agf outG outF B u L H ca0 i0 cb0 j0
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(mq:derives G(bank q))(raw:derives G(ArithmeticCheckerFacts.model(grid 3)(grid 2)(Succ(grid 3))))(marks:derives G(ArithmeticStampCopyProgram.model(grid 5)(grid 2)(Succ(grid 3))(grid 4)))
 (operator:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (arg:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))(step:derives G(edge grid beta v))(out:derives G(row q e n(v 12)(v 13)outG outF))
 (begin0:derives G(ArithmeticFusedOccurrenceCopyHead.shape true(v 11)))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (entry:derives G(lower K(slots n D z(v 7)C returned T ca i cb j)(v 11)xr h yr script))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(ih:derives G(past M N gh)):
 derives G(read q n(v 12)(v 13)i0 j0).
Proof.
 pose(used:=ArithmeticDevelopedReturnedProductGrades.of_lower _ _ _ _ _ _ _ _ entry).
 pose(body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))).
 eapply(at_classifier G X Z K M Y p q grid v n D U C z T ca i cb j yr script cb j budget d e gh fh agf outG outF B u L H ca0 i0 cb0 j0);first[assumption|exact(ArithmeticDevelopedLowerSortReturn.ByReturn N mn ih)].
Qed.
End ArithmeticDevelopedRawLowerReturn.
Print Assumptions ArithmeticDevelopedRawLowerReturn.at_application.
