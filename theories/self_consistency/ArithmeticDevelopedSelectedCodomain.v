(** At a selected variable body the codomain read alone identifies the
    returned classifier with the caller's operand classifier endpoint. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedSelectedVariable EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedVariableClassifier ArithmeticDevelopedSelectedReturnTyping ArithmeticCapturedBinderRows ArithmeticFusedOccurrenceCopyChoice
 ArithmeticOccurrenceRouteAlternatives ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticDevelopedReadbackAgreement
 ArithmeticReadbackNormalTransport ArithmeticNormalCarrier ArithmeticTypedSourceTransfer ArithmeticNormalReadIdentity ArithmeticTypedSourcePackets
 ArithmeticShiftCancellation ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticSelectedStampWitness ArithmeticDevelopedNestedArgumentPrice
 ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedSweepPriceQuery ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformRankedNodes ArithmeticTreeCodes ArithmeticRankedLookupInterfaces
 ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticStampCopyProgram ArithmeticFusedOccurrenceCopyHead ArithmeticLiftedPassStorage
 ArithmeticDevelopedRegisteredBeta ArithmeticParallelPassObservation ArithmeticOccurrenceCopyDescent ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkTable
 ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedRegisteredLeafCallee ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticLiftedPassConstructors ArithmeticFusedOccurrenceCopySweepRows
 ArithmeticTreeDeductions.
Module ArithmeticDevelopedSelectedCodomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation xt:=(binary GExtend). Local Abbreviation var:=(unary TVar).
Local Abbreviation raw Q op xs:=(ArithmeticCheckerFacts.fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation model:=ArithmeticCheckerFacts.model. Local Abbreviation rd:=ArithmeticTypedSourcePackets.read.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Lemma read_again G P Q n src d y h u (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (first:derives G(rd P n src d y))(later:derives G(rd Q n y h u)):derives G(Eq y u).
Proof.
 eapply(ArithmeticDevelopedReadbackAgreement.together G P Q(ArithmeticNormalCarrier.limit(normal_bound P))_ mp mq).
 intros J f K more mk ip iq room;rewrite ArithmeticNormalCarrier.limit_rename in room.
 pose(P0:=rename_parameters f P);pose(Q0:=rename_parameters f Q).
 assert(c:derives J(conditions P0))by(lift more mp conditions_rename).
 assert(normal:derives J(nf K(rn f n)(rn f y))).
 { eapply(ArithmeticReadbackNormalTransport.readback_normal J true(normal_bound P0)(normal_bound K)(syntax_bound P0)(syntax_bound K)
   (syntax_table P0)(syntax_table K)(normal_table P0)(normal_table K)(rn f n)(rn f src)(rn f d)(rn f y)).
   - exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ip))).
   - exact room.
   - exact(original_model _ _ c).
   - exact(original_model _ _ mk).
   - exact(normal_model _ _ c).
   - exact(normal_model _ _ mk).
   - lift more first ArithmeticTypedSourcePackets.read_rename. }
 eapply(ArithmeticNormalReadIdentity.readback_identity J true(normal_bound K)(syntax_table K)(Succ(syntax_bound K))(normal_table K)(rn f n)(rn f y)(rn f h)(rn f u));
 [exact(normal_model _ _ mk)|exact normal|eapply ArithmeticTypedSourceTransfer.auxiliary;[exact iq|lift more later ArithmeticTypedSourcePackets.read_rename]].
Qed.
Definition variable := ArithmeticDevelopedSelectedVariable.variable.

Theorem at_read G q K B Q n D A body C z typRaw typScript T argRaw argScript
 (mq:derives G(model(q 0)(q 1)(Succ(q 0))))(mk:derives G(conditions K))(mb:derives G(conditions B))(mQ:derives G(conditions Q))
 (selection:derives G(picked q Zero body))(typed:derives G(ty K(Succ n)(xt D A)body C))
 (cod:derives G(row B n Zero z C typRaw typScript T))(operand:derives G(rd Q n argRaw argScript A)):derives G(Eq A T).
Proof.
 pose(shift:=variable G q K n D A body C mq mk selection typed).
 pose(restored:=ArithmeticShiftCancellation.cross_model G(syntax_bound K)(syntax_table K)(syntax_bound B)(syntax_table B)Zero z A C typRaw
  (original_model _ _ mk)(original_model _ _ mb)shift(and_left _ _ _ cod)).
 assert(again:derives G(rd B n A typScript T))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cod)];eqs).
 exact(read_again G Q B n argRaw argScript A typScript T mQ mb operand again).
Qed.

Local Abbreviation fs:=(nat->term). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation box:=ArithmeticDevelopedNestedArgumentPrice.box. Local Abbreviation seen:=ArithmeticLiftedPassCases.observations.
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps.
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation price:=ArithmeticDevelopedEndpointPriceQuery.query.
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Theorem at_application G X E p q n fn x C o (v:fs) Aout Bout input mark K0 D0 B z Cal Braw Bscript T K k D arg raw script L H Y ca i cb j
 (Q:=obs X)(table:=ArithmeticLiftedPassStorage.fields p)
 (store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (step:derives G(seen table beta v))(out:derives G(Eq(v 12)(lam Aout Bout)))
 (caller:derives G(orig X(Succ n)E fn x C o))(mk:derives G(conditions K0))(mb:derives G(conditions B))(mK:derives G(conditions K))
 (typed:derives G(ty K0(Succ n)(xt D0(v 7))(v 11)Cal))(cod:derives G(row B n Zero z Cal Braw Bscript T))
 (original:derives G(row K n k arg(o 0)raw script(v 7)))(endpoint:derives G(Eq T(pi L H)))
 (after:derives G(grades Y n D L H ca i cb j))(pass:derives G(keeps p n input mark(v 8)(v 10)))
 (child:derives G(price Q K Y E D p n k arg(o 0)input mark(pair(v 8)(v 10)))):
 derives G(Or(shape true(v 11))(reading(pars p)n(v 12)(v 13)i j)).
Proof.
 pose(machine:=ArithmeticDevelopedRegisteredBeta.raw_table _ _ _ store frame).
 pose(marks:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 pose(choice:=ArithmeticDevelopedNestedArgumentPrice.origin G table v Aout Bout machine marks step out).
 eapply or_elim;[exact choice|apply or_left,here|apply or_right].
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(data:=here K H)end.
 pose(ids:=and_right _ _ _ (and_right _ _ _ data)).
 pose(cost:=at_read J(box table)K0 B K n D0(v 7)(v 11)Cal z Braw Bscript T raw script
  (under _ _ _ machine)(under _ _ _ mk)(under _ _ _ mb)(under _ _ _ mK)(and_left _ _ _ data)
  (under _ _ _ typed)(under _ _ _ cod)(under _ _ _ (and_right _ _ _ original))).
 exact(ArithmeticDevelopedNestedArgumentPrice.at_endpoint J X E p n fn x C o v Aout Bout input mark(v 7)K k D arg raw script L H Y ca i cb j
  (under _ _ _ caller)(and_left _ _ _ ids)(and_right _ _ _ ids)(under _ _ _ out)(under _ _ _ original)
  (transitivity _ _ _ _ cost(under _ _ _ endpoint))(under _ _ _ after)(under _ _ _ pass)(under _ _ _ child)).
Qed.
Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator.
Lemma body_type G X Z n D A t V C l (operator:derives G(signed X Z n D(lam A t)V l))(product:derives G(Eq V(pi A C))):
 derives G(ty(obs X)(Succ n)(xt D A)t C).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D(lam A t)V l _ (and_left _ _ _ operator)(and_right _ _ _ operator)).
 intros J f k w more depth ctx subj classifier mark head kids.
 rewrite ArithmeticBinaryConstructors.binary_rename in subj;destruct k as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ product)as p;cbn[rename_formula]in p;rewrite ArithmeticBinaryConstructors.binary_rename in p.
 pose(cal:=and_left _ _ _ (and_right _ _ _ head));pose(together:=transitivity _ _ _ _ (symmetry _ _ _ p)(transitivity _ _ _ _ classifier cal)).
 pose(cd:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ together);pose(ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj).
 pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj).
 pose(ct:=ArithmeticBinaryConstructors.binary_equal _ GExtend _ _ _ _ ctx ann);pose(dep:=successor _ _ _ depth).
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_left _ _ _ head)))];eqs.
Qed.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation register:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation edge:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation stamp:=ArithmeticLiftedPassProgram.function_label.
(** Both recursive children are observed at their actual input and output
    marks. An application-headed argument has a nonlambda copied input. *)
Theorem at_children G X Z P w Q U D0 V C0 oh th addr0 addr1 depth uf p q n fn x C o left lmark right rmark f0 fl x0 xl
 (v:fs) Aout Bout B z Cal Braw Bscript T K k D arg raw script L H Y ca i cb j
 (E:term)(addr:=fun idx=>nth idx[Succ n;E;addr0;addr1;depth;uf]Zero)
 (auth:derives G(grant X Z P w Q U D0 V C0 oh th))(level:derives G(Eq n(w 3)))(caller:derives G(orig X(Succ n)E fn x C o))
 (left0:derives G(register X Z P w addr fn(o 10)left lmark(pi(o 0)(o 1))(o 9)(o 11)))
 (right0:derives G(register X Z P w addr x(o 12)right rmark(o 0)(o 3)(o 13)))
 (fs0:bd G p depth left lmark)(fs1:bd G p n f0 fl)(fp:derives G(path p(key depth left lmark)(key n f0 fl)))
 (as0:bd G p depth right rmark)(as1:bd G p n x0 xl)(ap:derives G(path p(key depth right rmark)(key n x0 xl)))
 (fn_leaf:derives G(Not(shape false fn)))(arg_app:derives G(shape false x))
 (store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (lhs:derives G(edge(ArithmeticLiftedPassStorage.fields p)n f0 fl(lam(v 7)(v 11))(stamp beta v)))
 (step:derives G(seen(ArithmeticLiftedPassStorage.fields p)beta v))(out:derives G(Eq(v 12)(lam Aout Bout)))
 (product:derives G(Eq V(pi(v 7)Cal)))(mb:derives G(conditions B))(mK:derives G(conditions K))
 (cod:derives G(row B n Zero z Cal Braw Bscript T))(original:derives G(row K n k arg(o 0)raw script(v 7)))
 (endpoint:derives G(Eq T(pi L H)))(after:derives G(grades Y n D L H ca i cb j))
 (child:derives G(price(obs X)K Y E D p n k arg(o 0)x0 xl(pair(v 8)(v 10)))):
 derives G(Or(shape true(v 11))(reading(pars p)n(v 12)(v 13)i j)).
Proof.
 pose(table:=ArithmeticLiftedPassStorage.fields p).
 pose(op:=ArithmeticDevelopedRegisteredLeafCallee.at_sweep G X Z P w Q U D0 V C0 oh th addr p n fn x C o left lmark f0 fl table(lam(v 7)(v 11))(stamp beta v)(v 7)(v 11)
  auth level caller left0 fs0 fs1 fp fn_leaf(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store)))lhs(eq_reflexivity _ _)).
 pose(notlam:=ArithmeticDevelopedNestedArgumentPrice.at_registered G X Z P w Q U D0 V C0 oh th addr p n x(o 0)(o 12)right rmark(o 3)(o 13)x0 xl auth level right0 as0 as1 ap arg_app).
 pose(body:=body_type G X Z n D0(v 7)(v 11)V Cal(stamp beta v)op product).
 exact(at_application G X E p q n fn x C o v Aout Bout x0 xl(obs X)D0 B z Cal Braw Bscript T K k D arg raw script L H Y ca i cb j
  store frame step out caller ltac:(field auth)mb mK body cod original endpoint after(ArithmeticFusedOccurrenceCopySweepRows.skip G p n x0 xl(v 8)(v 10)notlam)child).
Qed.
End ArithmeticDevelopedSelectedCodomain.
Print Assumptions ArithmeticDevelopedSelectedCodomain.at_read.
Print Assumptions ArithmeticDevelopedSelectedCodomain.at_application.
Print Assumptions ArithmeticDevelopedSelectedCodomain.at_children.
