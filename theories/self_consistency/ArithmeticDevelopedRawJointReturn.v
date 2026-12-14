(** Read both grades at the physical output of an ordinary beta observation.
    The recursive operand query handles selection. The other case uses the
    signed callee, the genuine component reads and the strict lower grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticDevelopedRawCalleeFormation ArithmeticTreeCodes ArithmeticFusedCalleeReadNormal ArithmeticFusedSymbolicFreshLookup ArithmeticSourceSubstitutionReadbackPrice ArithmeticFusedZeroHead
 ArithmeticDevelopedReturnedProductGrades ArithmeticTermTowerBounds ArithmeticHereditaryNormalSyntax ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassStorage
 ArithmeticParallelPassObservation ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedRawLowerReturn ArithmeticDevelopedSelectedCodomain
 ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedRegisteredBeta ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry
 ArithmeticCapturedBinderRows ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedReturnGradeInduction
 ArithmeticRankedRedexCases ArithmeticRankedLookupInterfaces ArithmeticFusedRetainedCalleeFormation ArithmeticWorkerBodyLabelledLambda
 ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticFusedExposedCalleeRow ArithmeticFusedCalleeProductRead ArithmeticDevelopedLowerSortReturn
 ArithmeticFusedCompactVariableOrigin ArithmeticOrderDeductions ArithmeticDevelopedSignedLowerCallee ArithmeticRankedRedexProgram ArithmeticDevelopedRegisteredLeafCallee ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRegisteredOperandCopy
 ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedNestedArgumentPrice ArithmeticFusedOccurrenceCopySweepRows ArithmeticLiftedPassConstructors.
Module ArithmeticDevelopedRawJointReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation tables:=ArithmeticLiftedPassStorage.fields. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation stamp:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row. Local Abbreviation read p:=(ArithmeticFusedOccurrenceCopyInterface.reading(ArithmeticUniformRankedNodes.pars p)).
Local Abbreviation pass:=ArithmeticLiftedPassCases.observations. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation past:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation scope p n t:=(ArithmeticCheckerFacts.fact(p 3)(Succ(p 1))Scope[n;t]).
Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation observed:=ArithmeticCapturedBinderRows.row. Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation query:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Lemma under_sort G M rank A (w:ArithmeticDevelopedLowerSortReturn.witness G M rank):
 ArithmeticDevelopedLowerSortReturn.witness (A::G) M rank.
Proof. destruct w as [sorts|N incl lower0].
 - apply ArithmeticDevelopedLowerSortReturn.BySort,under;exact sorts.
 - apply(ArithmeticDevelopedLowerSortReturn.ByReturn N);apply under;assumption.
Qed.
Lemma at_basis G X Z K M Y p q (v:nat->term) n D U C z T ca i cb j yr script ct jt budget
 d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (operator:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (operand:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))
 (step:derives G(pass(tables p)beta v))(out:derives G(row p e n(v 12)(v 13)outG outF))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (entry:derives G(ArithmeticDevelopedReturnedProductGrades.classifier K(slots n D z(v 7)C Zero T ca i cb j)yr script ct jt))
 (body:derives G(ArithmeticTypedEnvironmentSyntax.typing K(Succ n)(binary GExtend D(v 7))(v 11)C))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(sorts:ArithmeticDevelopedLowerSortReturn.witness G M gh)
 (caller:derives G(original X(Succ n)E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(observed S n k arg(o 0)raw hist(v 7)))
 (right_sweep:derives G(keeps p n input label(v 8)(v 10)))(child:derives G(query(obs X)S Y E D p n k arg(o 0)input label(pair(v 8)(v 10)))):
 derives G(read p n(v 12)(v 13)i0 j0).
Proof.
 assert(cod:derives G(observed K n Zero z C yr script T))by(field entry).
 pose(choice:=ArithmeticDevelopedSelectedCodomain.at_application G X E p q n fn x W o v B u input label K D K z C yr script T S k D arg raw hist L H Y ca0 i0 cb0 j0
  store frame step end0 caller mk mk ms body cod arg_read last after right_sweep child).
 eapply or_elim;[exact choice| |apply here].
 pose(machine:=ArithmeticDevelopedRegisteredBeta.raw_table _ _ _ store frame).
 pose(marks:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 eapply(ArithmeticDevelopedRawLowerReturn.at_classifier _ X Z K M Y p p(tables p)v n D U C z T ca i cb j yr script ct jt budget
  d e gh fh agf outG outF B u L H ca0 i0 cb0 j0);first[apply here|apply under;assumption|exact(under_sort _ _ _ _ sorts)].
Qed.
Theorem at_lower G X Z K M N Y p q (v:nat->term) n D U C z T returned ca i cb j xr h yr script budget
 d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (operator:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (operand:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))
 (step:derives G(pass(tables p)beta v))(out:derives G(row p e n(v 12)(v 13)outG outF))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (entry:derives G(lower K(slots n D z(v 7)C returned T ca i cb j)(v 11)xr h yr script))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(ih:derives G(past M N gh))
 (caller:derives G(original X(Succ n)E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(observed S n k arg(o 0)raw hist(v 7)))
 (right_sweep:derives G(keeps p n input label(v 8)(v 10)))(child:derives G(query(obs X)S Y E D p n k arg(o 0)input label(pair(v 8)(v 10)))):
 derives G(read p n(v 12)(v 13)i0 j0).
Proof.
 pose(used:=ArithmeticDevelopedReturnedProductGrades.of_lower _ _ _ _ _ _ _ _ entry).
 pose(body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ entry)))).
 eapply(at_basis G X Z K M Y p q v n D U C z T ca i cb j yr script cb j budget d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label);first[assumption|exact(ArithmeticDevelopedLowerSortReturn.ByReturn N mn ih)].
Qed.
Lemma at_fields G X Z K M Y p q (v:nat->term) n D U C z T ca i cb j yr script budget
 d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label R bnd c0 cost
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (operator:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (operand:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))
 (step:derives G(pass(tables p)beta v))(out:derives G(row p e n(v 12)(v 13)outG outF))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (bk:derives G(inc R K))(space:derives G(And(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(syntax_bound K))(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(normal_bound K))))
 (rank_bound:derives G(Le(normal_bound R)bnd))
 (declaration:derives G(ArithmeticDevelopedRawCalleeFormation.fields K n D(v 7)(v 11)C ca i cb j))
 (argument:derives G(ArithmeticFusedCompactVariableOrigin.typed K n D z(v 7)))(classifier:derives G(ArithmeticWorkerBodyLabelledLambda.sorted K n D T c0 cost))

 (type_read:derives G(observed R n Zero z C yr script T))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(sorts:ArithmeticDevelopedLowerSortReturn.witness G M gh)
 (caller:derives G(original X(Succ n)E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(observed S n k arg(o 0)raw hist(v 7)))
 (right_sweep:derives G(keeps p n input label(v 8)(v 10)))(child:derives G(query(obs X)S Y E D p n k arg(o 0)input label(pair(v 8)(v 10)))):
 derives G(read p n(v 12)(v 13)i0 j0).
Proof.
 pose(decl:=and_right _ _ _ declaration).
 pose(formed:=and_left _ _ _ decl).
 pose(before:=ArithmeticFusedZeroHead.children G K ArithmeticBinaryConstructors.PiNode n(v 7)C mk(and_left _ _ _ declaration)).
 pose(seen:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ bk type_read).
 pose(limit:=fun idx=>ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G R n yr script T idx(and_right _ _ _ type_read))rank_bound).
 pose(normal:=ArithmeticFusedCalleeReadNormal.from_read G K K bnd n yr script T mk mk(and_left _ _ _ space)(and_right _ _ _ space)(limit 0)(limit 3)(and_right _ _ _ seen)).
 assert(used:derives G(ArithmeticDevelopedReturnedProductGrades.classifier K(slots n D z(v 7)C Zero T ca i cb j)yr script c0 cost)).
 { unfold ArithmeticDevelopedReturnedProductGrades.classifier;repeat first[exact argument|exact seen|exact normal|field classifier|field(and_left _ _ _ formed)|field(and_right _ _ _ formed)|field before|apply and_intro]. }
 pose(body:=and_right _ _ _ decl).
 eapply(at_basis G X Z K M Y p q v n D U C z T ca i cb j yr script c0 cost budget d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label);assumption.
Qed.
Theorem at_codomain G X Z K M Y p q (v:nat->term) n D U C z T ca i cb j yr script budget
 d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label R bnd c0 cost
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (operator:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (operand:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))
 (step:derives G(pass(tables p)beta v))(out:derives G(row p e n(v 12)(v 13)outG outF))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (bk:derives G(inc R K))(space:derives G(And(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(syntax_bound K))(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(normal_bound K))))
 (rank_bound:derives G(Le(normal_bound R)bnd))
 (declaration:derives G(ArithmeticFusedRetainedCalleeFormation.certified K n D(v 7)(v 11)C ca i cb j))
 (argument:derives G(ArithmeticFusedCompactVariableOrigin.typed K n D z(v 7)))(classifier:derives G(ArithmeticWorkerBodyLabelledLambda.sorted K n D T c0 cost))

 (type_read:derives G(observed R n Zero z C yr script T))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(sorts:ArithmeticDevelopedLowerSortReturn.witness G M gh)
 (caller:derives G(original X(Succ n)E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(observed S n k arg(o 0)raw hist(v 7)))
 (right_sweep:derives G(keeps p n input label(v 8)(v 10)))(child:derives G(query(obs X)S Y E D p n k arg(o 0)input label(pair(v 8)(v 10)))):
 derives G(read p n(v 12)(v 13)i0 j0).
Proof.
 pose(data:=ArithmeticDevelopedRawCalleeFormation.of_formed _ _ _ _ _ _ _ _ _ _ _ declaration).
 eapply(at_fields G X Z K M Y p q v n D U C z T ca i cb j yr script budget d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label R bnd c0 cost);assumption.
Qed.
Theorem from_reads G X Z K M N Y p q (v:nat->term) n D U C z T returned ca i cb j xr h yr script budget
 d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label R bnd c0 cost
 (mx:derives G(conditions(obs X)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (operator:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (operand:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))
 (step:derives G(pass(tables p)beta v))(out:derives G(row p e n(v 12)(v 13)outG outF))(end0:derives G(Eq(v 12)(lam B u)))
 (signed:derives G(op X Z n D(lam(v 7)(v 11))U(stamp beta v)))(model0:derives G(rank(src X)))
 (bk:derives G(inc R K))(space:derives G(ArithmeticFusedExposedCalleeRow.space bnd K))
 (limits:ArithmeticFusedCalleeProductRead.bounds G bnd[n;D;z;v 7;j])(rank_bound:derives G(Le(normal_bound R)bnd))
 (declaration:derives G(ArithmeticFusedRetainedCalleeFormation.certified K n D(v 7)(v 11)C ca i cb j))
 (argument:derives G(ArithmeticFusedCompactVariableOrigin.typed K n D z(v 7)))(classifier:derives G(ArithmeticWorkerBodyLabelledLambda.sorted K n D T c0 cost))
 (sorts:ArithmeticDevelopedLowerSortReturn.witness G K gh)
 (body_read:derives G(observed R n Zero z(v 11)xr h returned))(type_read:derives G(observed R n Zero z C yr script T))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(ih:derives G(past M N gh))
 (caller:derives G(original X(Succ n)E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(observed S n k arg(o 0)raw hist(v 7)))
 (right_sweep:derives G(keeps p n input label(v 8)(v 10)))(child:derives G(query(obs X)S Y E D p n k arg(o 0)input label(pair(v 8)(v 10)))):
 derives G(read p n(v 12)(v 13)i0 j0).
Proof.
 pose(small:=ArithmeticTermTowerBounds.height_monotone 128 640 ltac:(lia) G bnd).
 assert(room:derives G(And(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(syntax_bound K))(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(normal_bound K)))).
 { apply and_intro;eapply ArithmeticOrderDeductions.transitive;[exact small|exact(and_left _ _ _ space)|exact small|exact(and_right _ _ _ space)]. }
 eapply(at_codomain G X Z K M Y p q v n D U C z T ca i cb j yr script budget d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label R bnd c0 cost);first[assumption|exact(ArithmeticDevelopedLowerSortReturn.ByReturn N mn ih)].
Qed.
Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Theorem at_classifier_children G X Z K M Y p q (v:nat->term) n D U C z T ca i cb j yr script budget
 d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label R bnd c0 cost P w Q U0 W0 oh th a0 a1 depth addr0 u0 l0 x0 l1 f0 fl
 (addr:=fun idx=>nth idx[Succ n;E;a0;a1;depth;addr0]Zero)
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U0 D U W0 oh th))(level:derives G(Eq n(w 3)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (operator:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (operand:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))
 (step:derives G(pass(tables p)beta v))(out:derives G(row p e n(v 12)(v 13)outG outF))(end0:derives G(Eq(v 12)(lam B u)))
 (left:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w addr fn(o 10)u0 l0(pi(o 0)(o 1))(o 9)(o 11)))
 (right:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w addr x(o 12)x0 l1(o 0)(o 3)(o 13)))
 (ls:bd G p depth u0 l0)(le0:bd G p n f0 fl)(lp:derives G(path p(key depth u0 l0)(key n f0 fl)))
 (rs:bd G p depth x0 l1)(re0:bd G p n input label)(rp:derives G(path p(key depth x0 l1)(key n input label)))
 (left_leaf:derives G(Not(shape false fn)))(right_app:derives G(shape false x))
 (lhs:derives G(ArithmeticLiftedPassConstructors.seen(tables p)n f0 fl(lam(v 7)(v 11))(stamp beta v)))
 (bk:derives G(inc R K))(space:derives G(And(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(syntax_bound K))(Le(ArithmeticTermTowerBounds.iterate 128 bnd)(normal_bound K))))
 (rank_bound:derives G(Le(normal_bound R)bnd))
 (declaration:derives G(ArithmeticFusedRetainedCalleeFormation.certified K n D(v 7)(v 11)C ca i cb j))
 (argument:derives G(ArithmeticFusedCompactVariableOrigin.typed K n D z(v 7)))(classifier:derives G(ArithmeticWorkerBodyLabelledLambda.sorted K n D T c0 cost))

 (type_read:derives G(observed R n Zero z C yr script T))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(sorts:ArithmeticDevelopedLowerSortReturn.witness G M gh)
 (caller:derives G(original X(Succ n)E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(observed S n k arg(o 0)raw hist(v 7)))
 (child:derives G(query(obs X)S Y E D p n k arg(o 0)input label(pair(v 8)(v 10)))):
 derives G(read p n(v 12)(v 13)i0 j0).
Proof.
 pose(signed:=ArithmeticDevelopedRegisteredLeafCallee.at_sweep G X Z P w Q U0 D U W0 oh th addr p n fn x W o u0 l0 f0 fl(tables p)(lam(v 7)(v 11))(stamp beta v)(v 7)(v 11)
  auth level caller left ls le0 lp left_leaf(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store)))lhs(eq_reflexivity _ _)).
 pose(no_lam:=ArithmeticDevelopedNestedArgumentPrice.at_registered G X Z P w Q U0 D U W0 oh th addr p n x(o 0)(o 12)x0 l1(o 3)(o 13)input label auth level right rs re0 rp right_app).
 pose(right_sweep:=ArithmeticFusedOccurrenceCopySweepRows.skip G p n input label(v 8)(v 10)no_lam).
 pose(res:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 eapply(at_codomain G X Z K M Y p q v n D U C z T ca i cb j yr script budget d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label R bnd c0 cost);first[assumption|field auth|exact(ArithmeticDevelopedRegisteredOperandCopy.price_model res)].
Qed.
Theorem at_children G X Z K M N Y p q (v:nat->term) n D U C z T returned ca i cb j xr h yr script budget
 d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label R bnd c0 cost P w Q U0 W0 oh th a0 a1 depth addr0 u0 l0 x0 l1 f0 fl
 (addr:=fun idx=>nth idx[Succ n;E;a0;a1;depth;addr0]Zero)
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U0 D U W0 oh th))(level:derives G(Eq n(w 3)))(mk:derives G(conditions K))(mm:derives G(conditions M))(my:derives G(conditions Y))
 (km:derives G(inc K M))(mn:derives G(inc M N))(fit:derives G(size K budget))(cash:derives G(funds budget M))
 (mp:derives G(bank p))(store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (operator:derives G(row p d n(lam(v 7)(v 11))(stamp beta v)gh fh))
 (operand:derives G(row p d n(v 8)(v 10)(v 15)agf))(sc:derives G(scope p n(v 8)))
 (step:derives G(pass(tables p)beta v))(out:derives G(row p e n(v 12)(v 13)outG outF))(end0:derives G(Eq(v 12)(lam B u)))
 (left:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w addr fn(o 10)u0 l0(pi(o 0)(o 1))(o 9)(o 11)))
 (right:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w addr x(o 12)x0 l1(o 0)(o 3)(o 13)))
 (ls:bd G p depth u0 l0)(le0:bd G p n f0 fl)(lp:derives G(path p(key depth u0 l0)(key n f0 fl)))
 (rs:bd G p depth x0 l1)(re0:bd G p n input label)(rp:derives G(path p(key depth x0 l1)(key n input label)))
 (left_leaf:derives G(Not(shape false fn)))(right_app:derives G(shape false x))
 (lhs:derives G(ArithmeticLiftedPassConstructors.seen(tables p)n f0 fl(lam(v 7)(v 11))(stamp beta v)))
 (bk:derives G(inc R K))(space:derives G(ArithmeticFusedExposedCalleeRow.space bnd K))
 (limits:ArithmeticFusedCalleeProductRead.bounds G bnd[n;D;z;v 7;j])(rank_bound:derives G(Le(normal_bound R)bnd))
 (declaration:derives G(ArithmeticFusedRetainedCalleeFormation.certified K n D(v 7)(v 11)C ca i cb j))
 (argument:derives G(ArithmeticFusedCompactVariableOrigin.typed K n D z(v 7)))(classifier:derives G(ArithmeticWorkerBodyLabelledLambda.sorted K n D T c0 cost))
 (sorts:ArithmeticDevelopedLowerSortReturn.witness G K gh)
 (body_read:derives G(observed R n Zero z(v 11)xr h returned))(type_read:derives G(observed R n Zero z C yr script T))
 (last:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca0 i0 cb0 j0))(ih:derives G(past M N gh))
 (caller:derives G(original X(Succ n)E fn x W o))(ms:derives G(conditions S))(arg_read:derives G(observed S n k arg(o 0)raw hist(v 7)))
 (child:derives G(query(obs X)S Y E D p n k arg(o 0)input label(pair(v 8)(v 10)))):
 derives G(read p n(v 12)(v 13)i0 j0).
Proof.
 pose(signed:=ArithmeticDevelopedRegisteredLeafCallee.at_sweep G X Z P w Q U0 D U W0 oh th addr p n fn x W o u0 l0 f0 fl(tables p)(lam(v 7)(v 11))(stamp beta v)(v 7)(v 11)
  auth level caller left ls le0 lp left_leaf(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store)))lhs(eq_reflexivity _ _)).
 pose(no_lam:=ArithmeticDevelopedNestedArgumentPrice.at_registered G X Z P w Q U0 D U W0 oh th addr p n x(o 0)(o 12)x0 l1(o 3)(o 13)input label auth level right rs re0 rp right_app).
 pose(right_sweep:=ArithmeticFusedOccurrenceCopySweepRows.skip G p n input label(v 8)(v 10)no_lam).
 pose(res:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 eapply(from_reads G X Z K M N Y p q v n D U C z T returned ca i cb j xr h yr script budget d e gh fh agf outG outF B u L H ca0 i0 cb0 j0 E fn x W o S k arg raw hist input label R bnd c0 cost);first[assumption|field auth|exact(ArithmeticDevelopedRegisteredOperandCopy.price_model res)].
Qed.
End ArithmeticDevelopedRawJointReturn.
Print Assumptions ArithmeticDevelopedRawJointReturn.at_children.
