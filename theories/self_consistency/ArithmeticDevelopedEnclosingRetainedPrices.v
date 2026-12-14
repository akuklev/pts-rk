(** Compare the signed source body with the returned physical label across
    a registered offset path and the retained branch of the actual firing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticOrderDeductions
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticSelectedStampWitness
 ArithmeticSelectedLambdaComparison ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkTable
 ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedOffsetLambda ArithmeticDevelopedNormalClass ArithmeticFusedOccurrenceCopyInterface ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticDomainSyntax ArithmeticDevelopedOffsetLambdaPath ArithmeticDevelopedNormalSupply ArithmeticDevelopedNormalObserver ArithmeticDevelopedTerminalOffset ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyTransport ArithmeticOccurrenceCopyCarrier ArithmeticStampCopySupply ArithmeticOccurrenceCopyDescent ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta
 ArithmeticUniformStampObservers ArithmeticUniformContractumSupply ArithmeticUniformRankedNodes ArithmeticFusedPathDeclarationNestedReturn
 ArithmeticDevelopedRetainedBodyClock ArithmeticDevelopedCopiedOperandPrices ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticTypingRowDescent ArithmeticTypedSourceTransfer ArithmeticOriginalApplicationOccurrences
 ArithmeticRankedLookupInterfaces ArithmeticDevelopedCertifiedShift ArithmeticDevelopedRetainedCallerProduct ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticDevelopedCompactPackage ArithmeticDevelopedLowerSortReturn ArithmeticTypedEnvironmentSyntax ArithmeticDevelopedDeclaredComponentGrades
 ArithmeticCapturedBinderRows ArithmeticTypingOffsetParameters ArithmeticCapturedBetaEndpoint ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticRankStampWitness ArithmeticDevelopedReturnedBinderOrigin ArithmeticFusedOccurrenceCopyHead ArithmeticApplicationGradeDecoration ArithmeticDevelopedPhysicalStructuralRules ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedBinderAlignment ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticRankedCompactRows
 ArithmeticFusedPathClosure ArithmeticDevelopedQueryPath ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedRegisteredChildren ArithmeticRankedGradeFunctionality ArithmeticDevelopedRegisteredOperandCopy
 ArithmeticDevelopedPhysicalSourceQueries ArithmeticDevelopedPhysicalQueryMotive ArithmeticFusedOccurrenceCopySweep ArithmeticDevelopedSweepPriceQuery ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticDevelopedFrameBetaQueries ArithmeticFusedSelectedTypedMarkWitness ArithmeticDevelopedSourceChecks ArithmeticSelectedStampProgram.
Module ArithmeticDevelopedEnclosingRetainedPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator.
Local Abbreviation seed:=ArithmeticDevelopedOffsetLambda.certified. Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation entry:=ArithmeticRankedRedexCases.entry. Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].

Lemma at_node G X Z n D A t U l g h goal (table:derives G(chart X Z))
 (typed:derives G(node X Z n D(lam A t)U l))(ranked:derives G(entry(src X)Zero n(lam A t)l g h))
 (go:forall J f i j,ext G J f->derives J(seed(src(rx f X))(rn f n)(lam(rn f A)(rn f t))(rn f l)i j)->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert_bounded G X Z n D(lam A t)U l goal table typed).
 intros J f rule v more bounds dep ctx subj classifier lab hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in subj.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 apply(go J f(v 5)(v 10)more);apply and_intro.
 - eapply ArithmeticDevelopedNormalClass.pack.
   unfold entry in ranked;pose proof(more _ ranked)as at0;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in at0;exact at0.
 - pose(w:=fun k=>nth k[v 0;v 1;v 6;v 7;v 8;Zero;v 11]Zero).
   eapply(ArithmeticFusedOccurrenceCopyInterface.pack J(src(rx f X))(rn f n)(lam(rn f A)(rn f t))(rn f l)(v 5)(v 10)w 0).
   + intros k lim;rewrite Nat.add_0_r;do 7(destruct k as [|k];[first[apply bounds;lia|apply zero]|]);lia.
   + apply and_intro;[exact subj|apply and_intro;[exact lab|]].
     eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hdr)))];repeat first[split|apply eq_reflexivity|exact tt|apply successor,symmetry;exact dep].
Qed.

Theorem at_body G X Z n D A B u U l cost al mark goal
 (outer:derives G(signed X Z n D(lam A(lam B u))U(bind l cost al mark)))
 (go:forall J f i j,ext G J f->derives J(seed(src(rx f X))(Succ(rn f n))(lam(rn f B)(rn f u))(rn f mark)i j)->derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D(lam A(lam B u))U(bind l cost al mark)goal(and_left _ _ _ outer)(and_right _ _ _ outer)).
 intros J f rule v more dep ctx subj classifier lab hdr kids;rewrite !ArithmeticBinaryConstructors.binary_rename in subj.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 unfold bind in lab;rewrite !ArithmeticCallSyntax.pair_rename in lab.
 pose(mark0:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ lab)).
 pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj);pose(depth:=successor _ _ _ dep).
 eapply(at_node J(rx f X)(rn f Z)(Succ(rn f n))(binary GExtend(v 18)(v 0))(rn f B)(rn f u)(v 4)(rn f mark)(v 10)(v 11)(rename_formula f goal)).
 - pose(h:=and_left _ _ _ outer);lift more h ArithmeticFusedSelectedTypedMarkTable.model_ren.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hdr)))];eqs.
 - intros K z i j next cert;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply(go K(fun t=>z(f t))i j (ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)).
   cbn[rename_term]in cert;rewrite ArithmeticSelectedStampWitness.ren_comp,!rename_term_comp in cert;exact cert.
Qed.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation copy:=ArithmeticUniformContractumSupply.certified. Local Abbreviation post:=ArithmeticUniformSweepBeta.post.

Lemma at_history G X p n origin grant m t l d g h i j
 (machine:derives G(rank(src X)))(model:derives G(bank p))(start:derives G(seed(src X)n origin grant i j))
 (left:bounds G p n origin grant)(right:bounds G p m t l)(route:derives G(path p(key n origin grant)(key m t l)))
 (reg:derives G(entry(pars p)d m t l g h)):derives G(reading(pars p)m t l i j).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R1 Z1 Y U T more fresh.
 rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose(pp:=rr f p);pose(X1:=rx f X).
 pose proof(more _ route)as way;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in way.
 pose proof(more _ start)as sd;rewrite ArithmeticDevelopedOffsetLambda.cert_ren in sd.
 pose proof(more _ model)as mb;rewrite ArithmeticUniformStampObservers.models_ren in mb.
 pose(old:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more machine).
 pose(done:=ArithmeticDevelopedOffsetLambdaPath.along J pp(ArithmeticRankStampWitness.carrier(obs X1))(ArithmeticSelectedStampWitness.ranks X1)
 (syntax_table(obs X1))(Succ(syntax_bound(obs X1)))R1 Z1 Y U T(rn f n)(rn f origin)(rn f grant)(rn f m)(rn f t)(rn f l)(rn f i)(rn f j)
 fresh mb old(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more left)(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more right)way sd).
 pose(new:=ArithmeticDevelopedNormalObserver.ranks _ _ _ _ _ _ _ fresh).
 unfold entry in reg;pose proof(more _ reg)as r;rewrite ArithmeticRankedRedexProgram.fact_rename in r.
 eapply or_elim;[exact done| |].
 all:match goal with |-derives (seed ?q _ _ _ _ _ :: _) _=>eapply(ArithmeticDevelopedTerminalOffset.register _ q(pars pp)(rn f m)(rn f m)(rn f t)(rn f l)(rn f i)(rn f j)(rn f d)(rn f g)(rn f h))end;
 [apply under;first[exact old|exact new]|apply under;exact(and_left _ _ _ (and_right _ _ _ mb))|eapply and_right;apply here|apply under;exact r].
Qed.

Theorem at_path G X p s r d old F cp mark flag n origin grant ai bi
 (machine:derives G(rank(src X)))(start:derives G(seed(src X)n origin grant ai bi))
 (left:bounds G p n origin grant)(right:bounds G p(Succ(s 1))(r 3)(r 11))
 (route:derives G(path p(key n origin grant)(key(Succ(s 1))(r 3)(r 11))))
 (fr:frame G p old s d r F)(al:derives G(aligned s r))(c:derives G(copy(worker p s r d)cp mark flag))
 (last:derives G(post p s r d mark flag)):derives G(reading(pars p)(s 1)(r 9)mark ai bi).
Proof.
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ view)))).
 pose(rd:=at_history G X p n origin grant(Succ(s 1))(r 3)(r 11)d(r 13)(r 16)ai bi machine bk start left right route body).
 pose(box:=ArithmeticOccurrenceCopyCarrier.fields(r 0)(r 1)(ArithmeticStampCopySupply.copy_cap(worker p s r d))cp).
 assert(cb:derives G(ArithmeticOccurrenceCopyDescent.models box))by(apply and_intro;[exact(ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ fr)|exact(and_left _ _ _ c)]).
 assert(action:derives G(ArithmeticOccurrenceCopyDescent.move box Zero(r 6)(r 7)(r 3)(r 11)(r 9)mark))by(apply and_intro;[exact(ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ fr)|exact(and_left _ _ _ (and_right _ _ _ c))]).
 assert(selected:derives G(ArithmeticSelectedStampProgram.selected(p 9)(ArithmeticUniformStampObservers.guard_size p)(Succ(s 1))Zero(r 3)(r 11)(s 7))).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact view].
   repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;exact(and_left _ _ _ al)]. }
 exact(ArithmeticFusedOccurrenceCopyTransport.copy G(pars p)p p box(s 1)(r 6)(r 7)(s 7)(r 8)(Succ(s 1))d(r 3)(r 11)ai bi Zero(Succ(s 1))(s 1)(r 9)mark d(s 10)flag
 (and_left _ _ _ (and_right _ _ _ bk))bk bk cb rd(and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr))(ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr)action
 selected (and_left _ _ _ last)).
Qed.

Lemma body_route G p s r d old F A t head fee left mark
 (n:=s 1)(fr:frame G p old s d r F)
 (start:bounds G p n(lam A t)(bind head fee left mark))(end0:bounds G p n(lam(r 2)(r 3))(r 4))
 (way:derives G(path p(key n(lam A t)(bind head fee left mark))(key n(lam(r 2)(r 3))(r 4)))):
 ArithmeticDevelopedRegisteredChildren.track G p(Succ n)t mark(Succ n)(r 3)(r 11).
Proof.
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(children:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(br:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ children))).
 pose(bounds0:=and_left _ _ _ br).
 pose(depth:=ArithmeticRankedCompactRows.field G(pars p)d(Succ n)(r 3)(r 11)(r 13)(r 16)1 bounds0).
 destruct start as [[nb tb]lb].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G ArithmeticBinaryConstructors.LamNode A t _ tb)as [_ tfit].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G ArithmeticBinaryConstructors.LamNode head fee left mark _ lb)as [[[_ _]_]mfit].
 split;[split;[exact(depth,tfit,mfit)|split;[split;[exact depth|]|];[exact(ArithmeticRankedCompactRows.field G(pars p)d(Succ n)(r 3)(r 11)(r 13)(r 16)2 bounds0)|exact(ArithmeticRankedCompactRows.field G(pars p)d(Succ n)(r 3)(r 11)(r 13)(r 16)3 bounds0)]]|].
 pose(projected:=ArithmeticDevelopedBinderAlignment.at_lambda G p n A t head fee left mark n(lam(r 2)(r 3))(r 4)(r 2)(r 3)(s 6)(r 14)(r 10)(r 11)
  bk(nb,tb,lb)end0 way(eq_reflexivity _ _)(and_left _ _ _ children)).
 eapply or_elim;[exact(and_right _ _ _ projected)| |apply here].
 eapply ArithmeticDevelopedBinderAlignment.dest;[apply here|apply ArithmeticFusedPathClosure.identity;apply ArithmeticDevelopedQueryPath.bounded_code;apply under;assumption].
Qed.

Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation tick:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation gr:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation named:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation prior:=ArithmeticDevelopedLowerSortReturn.witness.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation app:=(binary TApp). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Ltac geometry m h:=let a:=fresh in pose proof(m _ h)as a;rewrite ArithmeticFusedOperandScene.scene_ren,!ArithmeticBinaryConstructors.binary_rename in a;exact a.
Local Ltac operator_row m h:=let a:=fresh in pose proof(m _ h)as a;rewrite ArithmeticDevelopedRegisteredOperator.operator_ren,!ArithmeticBinaryConstructors.binary_rename in a;
 unfold bind in a;rewrite !ArithmeticCallSyntax.pair_rename in a;exact a.
Local Ltac weak_row m h:=let a:=fresh in pose proof(m _ h)as a;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in a;exact a.
Local Ltac product_eq m h:=let a:=fresh in pose proof(m _ h)as a;cbn[rename_formula]in a;rewrite ArithmeticBinaryConstructors.binary_rename in a;exact a.
Section Caller.
Context {G X Z K F T R budget v ctrl n k E D fn x W o U A B u l cost al mark parent}
 (Q:=obs X)(M:=dst F T R)(nested:=lam B u)(arg:=lam A nested)
 (res:sup G Q K M F T R budget v ctrl)(paid:derives G(tick Q K M F v ctrl(ord Q)))
 (place:derives G(scene Q F v ctrl n k E D arg))(old:derives G(orig X(Succ n)E fn x W o))
 (signed0:derives G(signed X Z n D arg U(bind l cost al mark)))(weak:derives G(named k U(pi(o 0)(o 1))))
 (cash:derives G(funded v K))(ih:prior G M parent)(low:derives G(Le(Succ(o 3))parent))(ms:derives G(rank(src X))).
Lemma at_original L H ca i cb j (shape:derives G(Eq W(pi L H)))(wanted:derives G(gr Q(Succ n)E L H ca i cb j)):
 derives G(seed(src X)(Succ n)nested mark i j).
Proof.
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ place))).
 eapply(at_body G X Z n D A B u U l cost al mark _ signed0).
 intros J f ai bi more start;unfold nested;rewrite ArithmeticDevelopedOffsetLambda.cert_ren,ArithmeticBinaryConstructors.binary_rename.
 pose(mx:=ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms).
 pose(comparison:=ArithmeticDevelopedRetainedBodyClock.compare J(rx f X)(rn f Z)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f ctrl)
  (rn f n)(rn f k)(rn f E)(rn f D)(rn f fn)(rn f x)(rn f W)(rr f o)(rn f U)(rn f L)(rn f H)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f parent)
  (rn f A)(lam(rn f B)(rn f u))(rn f l)(rn f cost)(rn f al)(rn f mark)(src(rx f X))(Succ(rn f n))ai bi
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res)ltac:(lift more paid ArithmeticFusedOperandStamp.row_ren)
  ltac:(unfold arg,nested in place;geometry more place)ltac:(lift more old ArithmeticOriginalApplicationOccurrences.origin_ren)
  ltac:(unfold arg,nested in signed0;operator_row more signed0)ltac:(weak_row more weak)ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren)
  (more _ cut)ltac:(product_eq more shape)ltac:(lift more wanted ArithmeticRankedLookupInterfaces.grades_ren)
  (ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih)(more _ low)mx mx(and_right _ _ _ start)).
 apply and_intro;[exact(and_left _ _ _ start)|eapply ArithmeticDevelopedReturnedBinderOrigin.regrade;[exact(and_right _ _ _ start)|apply symmetry;exact(and_left _ _ _ comparison)|apply symmetry;exact(and_right _ _ _ comparison)]].
Qed.
End Caller.
Section Endpoint.
Context {G X Z K F T R budget v ctrl n k E D fn x W o U A B u l cost al mark parent}
 (Q:=obs X)(M:=dst F T R)(nested:=lam B u)(arg:=lam A nested)
 (res:sup G Q K M F T R budget v ctrl)(paid:derives G(tick Q K M F v ctrl(ord Q)))
 (place:derives G(scene Q F v ctrl n k E D arg))(old:derives G(orig X(Succ n)E fn x W o))
 (signed0:derives G(signed X Z n D arg U(bind l cost al mark)))(weak:derives G(named k U(pi(o 0)(o 1))))
 (cash:derives G(funded v K))(ih:prior G M parent)(low:derives G(Le(Succ(o 3))parent))(ms:derives G(rank(src X))).
Theorem at_normalized raw script L H Y ca i cb j
 (actual:derives G(row K n k arg W raw script(pi L H)))(model:derives G(ArithmeticTypedSourceTransfer.models Y))
 (asked:derives G(gr Y n D L H ca i cb j)):derives G(seed(src X)(Succ n)nested mark i j).
Proof.
 pose(check:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(found:=ArithmeticDevelopedRetainedCallerProduct.at_caller G X Z n D A nested U(bind l cost al mark)k(Succ n)E fn x W o check signed0
  (ArithmeticFusedOccurrenceCopyHead.shape_at G true nested B u(eq_reflexivity G _))old weak).
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G W _ found);intros J f first second more shape.
 pose(X1:=rx f X);pose(K1:=rm f K);pose(M1:=rm f M).
 pose(rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 pose proof(more _ old)as old1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in old1.
 assert(sort0:derives J(ty(obs X1)(Succ(rn f n))(rn f E)(rn f W)(unary TSort(rn f(o 4)))))by field(and_left _ _ _ (and_right _ _ _ old1)).
 assert(subj:derives J(ty(obs X1)(Succ(rn f n))(rn f E)(app(rn f fn)(rn f x))(rn f W)))by field(and_left _ _ _ old1).
 pose(registered:=and_intro _ _ _ sort0(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready rs))sort0)).
 pose(normal:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ rs subj).
 pose proof(more _ actual)as row0;unfold arg,nested in row0;rewrite ArithmeticCapturedBinderRows.row_ren,!ArithmeticBinaryConstructors.binary_rename in row0.
 eapply(ArithmeticDevelopedCopiedOperandPrices.with_prices J X1 K1(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f ctrl)(ord(obs X1))(rn f n)(rn f k)
 (rn f E)(rn f D)(lam(rn f A)(lam(rn f B)(rn f u)))(rn f W)(rn f(o 4))first second(rn f raw)(rn f script)(rn f L)(rn f H)(rm f Y)(rn f ca)(rn f i)(rn f cb)(rn f j)_
 rs ltac:(lift more paid ArithmeticFusedOperandStamp.row_ren)(reflexive _ _)ltac:(unfold arg,nested in place;geometry more place)registered normal shape row0
 ltac:(lift more model ArithmeticTypedSourceTransfer.models_rename)ltac:(lift more asked ArithmeticRankedLookupInterfaces.grades_ren)).
 intros I z aa bb next prices;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fz:=fun a=>z(f a));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next).
 pose proof(next _ shape)as same;cbn[rename_formula]in same;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in same.
 unfold X1 in prices;rewrite ArithmeticSelectedStampWitness.ren_comp in prices;cbn[rename_term]in prices;rewrite !rename_term_comp in prices.
 unfold nested;rewrite ArithmeticDevelopedOffsetLambda.cert_ren,ArithmeticBinaryConstructors.binary_rename.
 eapply(@at_original I(rx fz X)(rn fz Z)(rm fz K)(rf fz F)(rn fz T)(rn fz R)(rn fz budget)(rn fz v)(rr fz ctrl)(rn fz n)(rn fz k)(rn fz E)(rn fz D)
  (rn fz fn)(rn fz x)(rn fz W)(rr fz o)(rn fz U)(rn fz A)(rn fz B)(rn fz u)(rn fz l)(rn fz cost)(rn fz al)(rn fz mark)(rn fz parent)
  (ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ both res)ltac:(lift both paid ArithmeticFusedOperandStamp.row_ren)
  ltac:(unfold arg,nested in place;geometry both place)ltac:(lift both old ArithmeticOriginalApplicationOccurrences.origin_ren)
  ltac:(unfold arg,nested in signed0;operator_row both signed0)ltac:(weak_row both weak)ltac:(lift both cash ArithmeticDevelopedCompactPackage.funded_ren)
  (ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ both ih)(both _ low)(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ both ms)
  (rn z first)(rn z second)aa(rn fz i)bb(rn fz j)same prices).
Qed.
End Endpoint.
Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Theorem at_registered G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy label flag R0 Pol
 fn x W o uf ml A B u head fee left mark raw script L H Y ca i cb j
 (n:=s 1)(arg:=lam A(lam B u))(M:=dst F T R)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy label flag R0 Pol)
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))
 (op:derives G(reg X Z P w(addr n a)fn(o 10)uf ml(pi(o 0)(o 1))(o 9)(o 11)))
 (op_history:track G p(a 4)uf ml n(s 2)(s 4))
 (source:derives G(Eq(w 5)arg))(stamp:derives G(Eq(w 6)(bind head fee left mark)))
 (shift:derives G(named(w 4)V(pi(o 0)(o 1))))
 (retained:track G p n arg(bind head fee left mark)n(lam(r 2)(r 3))(r 4))
 (actual:derives G(row K n(w 4)(w 5)W raw script(pi L H)))(model:derives G(ArithmeticTypedSourceTransfer.models Y))
 (asked:derives G(gr Y n D L H ca i cb j)):derives G(reading(pars p)n(r 9)label i j).
Proof.
 destruct ev as [[auth ready root decl res paid place my]level money ih site es kids fr align cp post lhs rhs].
 destruct retained as [[hs he]hpath].
 pose(bk:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(slots:=fun k=>match k with 2=>A|3=>lam B u|4=>left|5=>mark|10=>fee|11=>head|_=>Zero end).
 pose(startprice:=ArithmeticRankedGradeFunctionality.against G(src X)Zero(w 3)(w 5)(w 6)(w 7)oh(ArithmeticRankedRedexProgram.Binder true)slots
 (ArithmeticDevelopedRegisteredOperandCopy.price_model bk)(ArithmeticDevelopedRegisteredOperandCopy.replacement bk)(symmetry _ _ _ source)(symmetry _ _ _ stamp)).
 pose(kept:=ArithmeticDevelopedOffsetInduction.same_label _ _ _ _ _ _ _ _ hs he hpath).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(header:=ArithmeticPairDeductions.first _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ view))kept)).
 pose(height:=transitivity _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ header)startprice).
 destruct op_history as [[fs ft]fp].
 pose(answer:=ArithmeticDevelopedPhysicalSourceQueries.use _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ lhs op fs ft fp).
 pose(guard:=and_left _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs G _ p d kind s r kids)).
 pose(actualprice:=ArithmeticDevelopedSweepPriceQuery.use G(obs X)(Succ n)(a 1)p n(pi(o 0)(o 1))(s 2)(s 4)(lam(r 2)(r 3))(r 4)
 (o 0)(o 1)(o 2)(o 3)(o 4)(o 5)(r 2)(r 3)(and_left _ _ _ answer)(eq_reflexivity _ _)(eq_reflexivity _ _)ltac:(field(and_left _ _ _ caller))guard).
 pose(tags:=ArithmeticFusedOccurrenceCopyInterfaceUse.finish G p n(r 2)(r 3)(r 4)(o 3)(o 5)d n(s 6)(r 10)(r 11)(r 12)(r 13)(r 14)(r 15)(r 16)
 (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr)actualprice(ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr)).
 assert(low:derives G(Le(Succ(o 3))(w 7)))by(eapply left_equality;[apply successor,symmetry;exact(and_left _ _ _ tags)|eapply right_equality;[exact height|field view]]).
 assert(src0:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by field auth.
 assert(signed0:derives G(signed X Z n D arg V(bind head fee left mark)))by(apply and_intro;[field auth|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ src0)];eqs]).
 assert(machine:derives G(ArithmeticDevelopedSourceChecks.models X w))by field auth.
 pose(loc:=ArithmeticDevelopedPhysicalStructuralRules.depth_at _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ level)place).
 pose(loc0:=ArithmeticDevelopedFrameBetaQueries.scene_at _ _ _ _ _ _ _ _ _ _ _ source loc).
 assert(req:derives G(row K n(w 4)arg W raw script(pi L H)))by(apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ actual)];eqs|exact(and_right _ _ _ actual)]).
 pose(cert:=@at_normalized G X Z K F T R b v ctrl n(w 4)(a 1)D fn x W o V A B u head fee left mark(w 7)
 res paid loc0 caller signed0 shift money ih low (and_left _ _ _ machine)raw script L H Y ca i cb j req model asked).
 destruct(body_route G p s r d kind F0 A(lam B u)head fee left mark fr hs he hpath)as [[bs be]bp].
 exact(at_path G X p s r d kind F0 Copy label flag(Succ n)(lam B u)mark i j(and_left _ _ _ machine)cert bs be bp fr align cp post).
Qed.
End ArithmeticDevelopedEnclosingRetainedPrices.
Print Assumptions ArithmeticDevelopedEnclosingRetainedPrices.at_body.
Print Assumptions ArithmeticDevelopedEnclosingRetainedPrices.at_path.
Print Assumptions ArithmeticDevelopedEnclosingRetainedPrices.at_original.
Print Assumptions ArithmeticDevelopedEnclosingRetainedPrices.at_normalized.
Print Assumptions ArithmeticDevelopedEnclosingRetainedPrices.at_registered.
