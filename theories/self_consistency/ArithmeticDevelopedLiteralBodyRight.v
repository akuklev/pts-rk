(** The literal right child of a retained application has a declaration in the enclosing binder context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCapturedBinderRead
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticContextInsertionSyntax ArithmeticDevelopedCertifiedShift
 ArithmeticDevelopedClassifierFiring ArithmeticDevelopedClassifierSelectedReturn ArithmeticDevelopedCompactPackage ArithmeticDevelopedEnclosingRetainedLift ArithmeticDevelopedFiringOrigin
 ArithmeticDevelopedLambdaFlow ArithmeticDevelopedSelectedBody ArithmeticLiftedPassEdges ArithmeticLiftedPassInvariant ArithmeticLiftedPassStorage
 ArithmeticDevelopedLowerSortReturn ArithmeticDevelopedPhysicalOperand ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedRestoredCodomainGrades
 ArithmeticDevelopedRetainedBodyClock ArithmeticDevelopedReturnedBinderOrigin ArithmeticDevelopedSelectedClassifierSquare ArithmeticDevelopedSelectedCodomain
 ArithmeticDevelopedSelectedQueryReturn ArithmeticEquality ArithmeticFactTransport ArithmeticFormulaActions
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedMarkedCallerReturn ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyRigid
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOperandScene ArithmeticFusedOperandStamp
 ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSelectedApplication ArithmeticFusedSelectedSortHead
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSymbolicDeclarationRead
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicVariableDepth ArithmeticFusedZeroHead ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticLambdaClassifierComponents ArithmeticLogicalDeductions ArithmeticOccurrenceCopyDescent
 ArithmeticOccurrenceRouteAlternatives ArithmeticOffsetShiftEnvelopes ArithmeticOrderDeductions ArithmeticOriginalApplicationOccurrences
 ArithmeticPairDeductions ArithmeticParallelPassObservation ArithmeticProjectedRawInput ArithmeticRankedLookupInterfaces
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRigidReadback ArithmeticSelectedLambdaComparison
 ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticSelectedStampWitness ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTreeDeductions ArithmeticTypedEnvironmentSyntax ArithmeticTypedLambdaBody
 ArithmeticTypedModelSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticTypingFunctionality
 ArithmeticTypingOffsetParameters ArithmeticTypingRowDescent ArithmeticUniformContractumSupply ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticUniformSweepBetaSource ArithmeticUniformSweepChildren ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepSite EAProofTactics ElementaryArithmetic ElementaryArithmeticSyntax
 StructuralCodes.
Module ArithmeticDevelopedLiteralBodyRight.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation gr:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation clock:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation past:=ArithmeticDevelopedLowerSortReturn.witness.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Import EAProofTactics.ProjectField.
Local Abbreviation app:=(binary TApp). Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation mdl:=ArithmeticCheckerFacts.model.
Local Abbreviation fs:=(nat->term).
Local Ltac normal_ren h:=cbn[rename_formula rename_term]in h;repeat first[rewrite ArithmeticBinaryConstructors.binary_rename in h|unfold bind,tag in h;progress rewrite !ArithmeticCallSyntax.pair_rename in h|rewrite rename_term_comp in h].
Local Ltac eq_under m h:=let a:=fresh in pose proof(m _ h)as a;normal_ren a;exact a.

Lemma binder_row G X Z n D A t W hd fee al b
 (s:derives G(signed X Z n D(lam A t)(pi A W)(bind hd fee al b))):
 derives G(And(ty(obs X)n D(lam A t)(pi A W))(node X Z(Succ n)(xt D A)t W b)).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert G X Z n D _ _ _ _ (and_left _ _ _ s)(and_right _ _ _ s)).
 intros J f rule v more dep ctx subj typ lab hdr kids;normal_ren subj;normal_ren typ;normal_ren lab.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact subj];discriminate].
 pose(ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ subj);pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ subj).
 pose(cod:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ (transitivity _ _ _ _ typ(and_left _ _ _ (and_right _ _ _ hdr)))).
 pose(mark:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ lab)).
 pose(ex:=ArithmeticBinaryConstructors.binary_equal _ GExtend _ _ _ _ ctx ann);pose(depth:=successor _ _ _ dep).
 apply and_intro.
 - rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename.
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ hdr))];eqs.
 - rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename.
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ kids)];eqs.
Qed.

Local Abbreviation endpoint:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.

Lemma selected_shift G Y n D A t U box m k V W
 (my:derives G(conditions Y))(mm:derives G(mdl(box 0)(box 1)(Succ(box 0))))
 (actual:derives G(endpoint Y n D(lam A t)U))(picked:derives G(pick box Zero t))
 (outer:derives G(link k U(pi V W)))(scope:sc G m V):derives G(link Zero V W).
Proof.
 pose(ann:=ArithmeticFusedZeroHead.first G Y ArithmeticBinaryConstructors.LamNode n A t my(and_right _ _ _ actual)).
 eapply(ArithmeticLambdaClassifierComponents.choose G Y n D A t U _ my(and_right _ _ _ actual)(and_left _ _ _ actual)).
 intros J f C more shape;rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 pose(Y1:=rm f Y);pose proof(more _ my)as cfg;rewrite conditions_rename in cfg.
 pose proof(more _ (and_left _ _ _ actual))as value;change(derives J(rename_formula f(ty Y n D(lam A t)U)))in value;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in value.
 assert(typed:derives J(ty Y1(rn f n)(rn f D)(lam(rn f A)(rn f t))(pi(rn f A)C)))by(eapply ArithmeticFactTransport.transport;[|exact value];eqs).
 pose(bd:=and_right _ _ _ (ArithmeticTypedLambdaBody.body _ _ _ _ _ (rn f n)(rn f D)(rn f A)(rn f t)(rn f A)C(normal_model _ _ cfg)
  ltac:(lift more ann ArithmeticHereditaryNormalSyntax.normal_rename)typed)).
 pose(step:=ArithmeticDevelopedSelectedCodomain.variable J(rr f box)Y1(rn f n)(rn f D)(rn f A)(rn f t)C
   ltac:(lift more mm ArithmeticCheckerFacts.model_rename)cfg ltac:(lift more picked ArithmeticFusedOccurrenceCopyChoice.picked_ren)bd).
 pose(inner:=ArithmeticDevelopedCertifiedShift.record J(syntax_bound Y1)(syntax_table Y1)Zero(rn f A)C(original_model _ _ cfg)step).
 pose proof(more _ outer)as sh;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in sh.
 exact(ArithmeticDevelopedSelectedClassifierSquare.at_product J(rn f m)(rn f k)(rn f A)C(rn f V)(rn f W)
  (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more scope)inner(ArithmeticDevelopedRetainedBodyClock.change_input _ _ _ _ _ shape sh)).
Qed.

Lemma typed_identity G X Y n D A t U box m E fn x T o
 (cfg:derives G(conditions(obs X)))(my:derives G(conditions Y))(mm:derives G(mdl(box 0)(box 1)(Succ(box 0))))
 (actual:derives G(endpoint Y n D(lam A t)U))(picked:derives G(pick box Zero t))
 (old:derives G(orig X m E fn x T o))(outer:derives G(link Zero U(pi(o 0)(o 1)))):derives G(Eq T(o 0)).
Proof.
 eapply(ArithmeticDevelopedSelectedQueryReturn.original G X m E fn x T o cfg old).
 pose(cap:=ArithmeticFusedSymbolicDeclarationRead.room(obs X)).
 eapply(ArithmeticSourceModelWitnesses.with_model G cap);intros J f R N P H more _ _ _ _ mc.
 pose(Q:=obs(rx f X));pose(K:=ArithmeticTypedModelSyntax.instance(rn f cap)R N P H).
 assert(room:derives J(ArithmeticFusedMarkedCallerReturn.covers K Q)).
 {unfold ArithmeticFusedMarkedCallerReturn.covers,K,cap;rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren;apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover]. }
 pose proof(more _ old)as caller;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in caller.
 assert(val:derives J(ty Q(rn f m)(rn f E)(rn f x)(rn f(o 0))))by(pose(fields:=and_left _ _ _ caller);field fields).
 rewrite ArithmeticDevelopedCertifiedShift.witness_ren.
 eapply(selected_shift J(rm f Y)(rn f n)(rn f D)(rn f A)(rn f t)(rn f U)(rr f box)(rn f m)Zero(rn f(o 0))(rn f(o 1))).
 - lift more my conditions_rename.
 - lift more mm ArithmeticCheckerFacts.model_rename.
 - pose proof(more _ actual)as h;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - lift more picked ArithmeticFusedOccurrenceCopyChoice.picked_ren.
 - pose proof(more _ outer)as h;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - exact(ArithmeticFusedSelectedSortHead.classifier_scope J Q K(rn f m)(rn f E)(rn f x)(rn f(o 0))ltac:(lift more cfg conditions_rename)mc room val).
Qed.

(** The two selections identify the application result with this literal's
    classifier. The first selects the operator in the body. The second selects the body of
    the lambda at the endpoint of the operator read. *)
Lemma literal_declaration G X Z n D A fn B t W g fl b n0 D0 A0 t0 Y box box1
 (cfg:derives G(conditions(obs X)))(tb:derives G(chart X Z))(machine:derives G(mdl(box 0)(box 1)(Succ(box 0))))
 (machine1:derives G(mdl(box1 0)(box1 1)(Succ(box1 0))))
 (body:derives G(node X Z(Succ n)(xt D A)(app fn(lam B t))W(tag g fl b)))
 (var0:derives G(pick box Zero fn))(cy:derives G(conditions Y))(identity:derives G(endpoint Y n0 D0(lam A0 t0)A))(zero:derives G(pick box1 Zero t0)):
 derives G(node X Z(Succ n)(xt D A)(lam B t)W b).
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.application G X Z(Succ n)(xt D A)fn(lam B t)W(tag g fl b)_ tb body).
 intros J f o more marks old left right.
 pose(Q:=obs(rx f X)).
 pose proof(more _ cfg)as mq;rewrite conditions_rename in mq.
 pose proof(more _ machine)as mm;rewrite ArithmeticCheckerFacts.model_rename in mm.
 pose proof(more _ identity)as op;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename in op.
 pose proof(more _ var0)as v0;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren in v0.
 pose proof(more _ machine1)as mm1;rewrite ArithmeticCheckerFacts.model_rename in mm1.
 pose proof(more _ zero)as z0;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren in z0.
 rewrite !ArithmeticBinaryConstructors.binary_rename in old,right.
 assert(left_ty:derives J(ty Q(Succ(rn f n))(xt(rn f D)(rn f A))(rn f fn)(pi(o 0)(o 1))))by(pose(fields:=and_left _ _ _ old);field fields).
 pose(sft:=ArithmeticDevelopedSelectedCodomain.variable J(rr f box)Q(rn f n)(rn f D)(rn f A)(rn f fn)(pi(o 0)(o 1)) mm mq v0 left_ty).
 pose(wk:=ArithmeticDevelopedCertifiedShift.record J(syntax_bound Q)(syntax_table Q)Zero(rn f A)(pi(o 0)(o 1))(original_model _ _ mq)sft).
 pose(equal:=typed_identity J(rx f X)(rm f Y)(rn f n0)(rn f D0)(rn f A0)(rn f t0)(rn f A)(rr f box1)
  (Succ(rn f n))(xt(rn f D)(rn f A))(rn f fn)(lam(rn f B)(rn f t))(rn f W)o mq ltac:(lift more cy conditions_rename)mm1 op z0 old wk).
 unfold ArithmeticFusedSelectedApplication.label,tag in marks;rewrite !ArithmeticCallSyntax.pair_rename in marks.
 pose(bm:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ marks)).
 rewrite ArithmeticFusedSelectedTypedMark.row_ren,!ArithmeticBinaryConstructors.binary_rename.
 eapply ArithmeticFactTransport.transport;[|exact right];eqs.
Qed.

Lemma own_grades G X Z n D B t W b goal (tb:derives G(chart X Z))(lit:derives G(node X Z n D(lam B t)W b))
 (use:forall J f C ca ai cb bi,mv G J f->derives J(Eq(rn f W)(pi(rn f B)C))->
  derives J(gr(obs(rx f X))(rn f n)(rn f D)(rn f B)C ca ai cb bi)->
  derives J(rd(src(rx f X))(rn f n)(lam(rn f B)(rn f t))(rn f b)ai bi)->derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticFusedSelectedTypedMarkView.invert_bounded G X Z n D(lam B t)W b goal tb lit).
 intros J f rule v more rooms en ed et eW el hdr kids;normal_ren et.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 pose(ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et);pose(cal:=and_right _ _ _ hdr);pose(basic:=and_left _ _ _ hdr).
 pose(id:=ArithmeticBinaryConstructors.binary_equal J TPi _ _ _ _ (symmetry _ _ _ ann)(eq_reflexivity J(v 4))).
 apply(use J f(v 4)(v 3)(v 5)(v 9)(v 10)more(transitivity _ _ _ _ (transitivity _ _ _ _ eW(and_left _ _ _ cal))id)).
 - pose(left:=and_left _ _ _ (and_right _ _ _ basic));pose(right:=and_left _ _ _ (and_right _ _ _ cal)).
   pose(cx:=ArithmeticBinaryConstructors.binary_equal J GExtend _ _ _ _ ed ann);pose(dp:=successor _ _ _ en).
   apply and_intro;apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ left)]|exact(and_right _ _ _ left)|
   eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ right)]|exact(and_right _ _ _ right)];eqs.
 - pose(u:=fun k=>nth k[v 0;v 1;v 6;v 7;v 8;Zero;v 11]Zero).
   eapply(ArithmeticFusedOccurrenceCopyInterface.pack J(src(rx f X))(rn f n)(lam(rn f B)(rn f t))(rn f b)(v 5)(v 10)u 0).
   + intros k lim;rewrite Nat.add_0_r;do 7(destruct k as [|k];[first[apply rooms;lia|apply ArithmeticOrderDeductions.zero]|]);lia.
   + apply and_intro;[exact et|apply and_intro;[exact el|]].
     eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ cal))];repeat first[split|apply eq_reflexivity|exact tt|apply successor,symmetry;exact en].
Qed.

(** Compare at the registered original caller, even when its product and
    the literal's product are in different contexts. *)
Section Prices.
Context {G X K F T R budget v ctrl n k E D fn x U o A body W parent} {Z B t b:term}
 (Q:=obs X)(M:=dst F T R)(res:sup G Q K M F T R budget v ctrl)
 (paid:derives G(clock Q K M F v ctrl(ord Q)))(scene0:derives G(scene Q F v ctrl n k E D(lam A body)))
 (caller:derives G(orig X(Succ n)E fn x U o))(weak:derives G(link k(pi A W)(pi(o 0)(o 1))))
 (cash:derives G(funded v K))(ih:past G M parent)(low:derives G(Le(Succ(o 3))parent)).
Lemma at_issue P w p end0 i j z (point:derives G(ArithmeticDevelopedFiringOrigin.point X Z P w p end0 i j z))
 (depth:derives G(Eq(z 0)(Succ n)))(ctx:derives G(Eq(z 1)E))(address:derives G(Eq(z 6)(app fn x)))
 (typed:derives G(ty Q n D(lam A body)(pi A W)))(tb:derives G(chart X Z))
 (lit:derives G(node X Z(Succ n)(xt D A)(lam B t)W b)):
 derives G(rd(src X)(Succ n)(lam B t)b i j).
Proof.
 pose(cfg:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(facts:=and_right _ _ _ (and_left _ _ _ point)).
 pose(prices:=and_right _ _ _ facts).
 pose(issued:=ArithmeticDevelopedClassifierSelectedReturn.point_grades _ _ _ _ _ _ _ _ _ _ point).
 assert(asked:derives G(gr Q(Succ n)E(z 10)(z 11)(z 12)(z 13)(z 14)(z 15))).
 {apply and_intro;eapply ArithmeticFusedPathDeclarationNestedLambda.sorted_at;
  [exact depth|exact ctx|exact(and_left _ _ _ prices)|apply successor;exact depth|apply ArithmeticBinaryConstructors.binary_equal;[exact ctx|apply eq_reflexivity]|exact(and_right _ _ _ prices)]. }
 assert(registered:derives G(ty Q(Succ n)E(app fn x)(pi(z 10)(z 11)))).
 {eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ facts))))];eqs. }
 assert(oldty:derives G(ty Q(Succ n)E(app fn x)U))by(pose(h:=and_left _ _ _ caller);field h).
 pose(eq0:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ cfg)(normal_model _ _ cfg)oldty registered).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ scene0))).
 eapply(own_grades G X Z(Succ n)(xt D A)B t W b _ tb lit).
 intros J f C ca ai cb bi more shape form read0.
 rewrite ArithmeticFusedPathDeclarationNestedLambda.read_ren,ArithmeticBinaryConstructors.binary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename in form.
 pose(Y:=rx f X);pose(Q1:=obs Y).
 pose(eq1:=ArithmeticBinaryConstructors.binary_equal J TPi _ _ _ _ (eq_reflexivity J(rn f A))shape).
 pose proof(more _ typed)as ty1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename in ty1.
 pose proof(more _ weak)as weak1;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in weak1.
 assert(comp:derives J(And(Eq(rn f(z 13))ai)(Eq(rn f(z 15))bi))).
 { eapply(ArithmeticDevelopedRestoredCodomainGrades.at_replacement J Y(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f ctrl)
    (rn f n)(rn f k)(rn f E)(rn f D)(lam(rn f A)(rn f body))(rn f fn)(rn f x)(rn f U)(rr f o)
    (rn f(z 10))(rn f(z 11))(rn f(z 12))(rn f(z 13))(rn f(z 14))(rn f(z 15))(rn f parent)(rn f A)(rn f B)C Q1 ca ai cb bi).
   - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
   - lift more paid ArithmeticFusedOperandStamp.row_ren.
   - pose proof(more _ scene0)as h;rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticBinaryConstructors.binary_rename in h;exact h.
   - lift more caller ArithmeticOriginalApplicationOccurrences.origin_ren.
   - eapply ArithmeticFactTransport.transport;[|exact ty1];eqs.
   - exact(ArithmeticDevelopedRetainedBodyClock.change_input _ _ _ _ _ eq1 weak1).
   - lift more cash ArithmeticDevelopedCompactPackage.funded_ren.
   - exact(more _ cut).
   - eq_under more eq0.
   - lift more asked ArithmeticRankedLookupInterfaces.grades_ren.
   - exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ more ih).
   - exact(more _ low).
   - apply ArithmeticTypedSourceTransfer.joint;lift more cfg conditions_rename.
   - exact form. }
 eapply ArithmeticDevelopedReturnedBinderOrigin.regrade;[exact read0|apply symmetry;eapply transitivity;[exact(more _ (and_left _ _ _ issued))|exact(and_left _ _ _ comp)]|
 apply symmetry;eapply transitivity;[exact(more _ (and_right _ _ _ issued))|exact(and_right _ _ _ comp)]].
Qed.
End Prices.

Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation tables:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation appl:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation lab:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation request:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive ClassifierCopyBranches.grant).
Local Abbreviation graded:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation level:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Definition sel (p:fs) n t l g:=ArithmeticSelectedStampProgram.selected(p 9)(ArithmeticUniformStampObservers.guard_size p)n Zero t l g.
Local Abbreviation vertex:=ArithmeticFusedOccurrenceCopyTree.key.

(** A ReadN after the genuine operator sweep retains the very same zero
    variable in the normalized body. Its annotation can change. *)
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Definition body_image z t:=Ex(Eq(shift_term z)(lam(Var 0)(shift_term t))).
Lemma image_ren z t f:rename_formula f(body_image z t)=body_image(rn f z)(rn f t).
Proof. unfold body_image;cbn[rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma image_intro G z A t (e:derives G(Eq z(lam A t))):derives G(body_image z t).
Proof. eapply(ex_intro _ _ A);unfold inst;cbn[subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,!instantiate_shift_term;exact e. Qed.

Lemma variable_read G M box n t h z (mm:derives G(conditions M))(chosen:derives G(pick box Zero t))(r:derives G(read M n t h z)):
 derives G(Eq t z).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true box Zero t Zero Zero Zero);[exact chosen|].
 intros J f s more _ picked;pose(var0:=and_left _ _ _ picked).
 pose proof(more _ r)as read0;rewrite ArithmeticTypedSourcePackets.read_rename in read0.
 assert(vr:derives J(read(rm f M)(rn f n)(unary TVar(s 0))(rn f h)(rn f z)))by(eapply ArithmeticFactTransport.transport;[|exact read0];eqs).
 eapply transitivity;[exact var0|exact(ArithmeticRigidReadback.leaf J true _ _ _ _ _ _ _ _ _ (normal_model _ _ ltac:(lift more mm conditions_rename))vr)].
Qed.

Lemma read_body G M box n A t script z (mm:derives G(conditions M))(chosen:derives G(pick box Zero t))
 (r:derives G(read M n(lam A t)script z)):derives G(body_image z t).
Proof.
 eapply(ArithmeticCapturedBinderRead.observe G M true n A t script z _ mm r).
 intros J f ha hb U V more out cost left right;rewrite image_ren.
 pose(eq0:=variable_read J(rm f M)(rr f box)(Succ(rn f n))(rn f t)hb V ltac:(lift more mm conditions_rename) ltac:(lift more chosen ArithmeticFusedOccurrenceCopyChoice.picked_ren)right).
 eapply(image_intro J(rn f z)U(rn f t));eapply transitivity;[exact out|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry;exact eq0]].
Qed.
Lemma after_operator G M q box n u A t script z (mm:derives G(conditions M))(fq:derives G(ArithmeticParallelPassObservation.frame q))
 (edge:derives G(ArithmeticParallelPassObservation.obs q n u(lam A t)))(chosen:derives G(pick box Zero t))
 (r:derives G(read M n u script z)):derives G(body_image z t).
Proof.
 eapply or_elim;[exact edge| |].
 - match goal with |-derives (?H::?K) _=>pose(eq0:=and_right _ _ _ (here K H))end.
   eapply(read_body _ M box n A t script z);[apply under;exact mm|apply under;exact chosen|].
   eapply ArithmeticFactTransport.transport;[|apply under;exact r];eqs.
 - eapply(ArithmeticDevelopedPhysicalOperand.forward_pass _ M q n u(lam A t)script z _);[apply under;exact mm|apply under;exact fq|apply here|apply under;exact r|].
   intros J f Y c more ok _ _ rd0;rewrite image_ren;rewrite ArithmeticBinaryConstructors.binary_rename in rd0.
   eapply(read_body J Y(rr f box)(rn f n)(rn f A)(rn f t)c(rn f z)ok);[|exact rd0].
   pose proof(more _ (under _ _ _ chosen))as h;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren in h;exact h.
Qed.

Lemma literal_from_image G X Z n D A f B t W g fl b m Y z body box box1
 (cfg:derives G(conditions(obs X)))(tb:derives G(chart X Z))(machine:derives G(mdl(box 0)(box 1)(Succ(box 0))))
 (machine1:derives G(mdl(box1 0)(box1 1)(Succ(box1 0))))
 (app_row:derives G(node X Z(Succ n)(xt D A)(app f(lam B t))W(tag g fl b)))
 (lhs:derives G(pick box Zero f))(my:derives G(conditions Y))(value:derives G(endpoint Y m D z A))
 (image:derives G(body_image z body))(chosen:derives G(pick box1 Zero body)):
 derives G(node X Z(Succ n)(xt D A)(lam B t)W b).
Proof.
 eapply ex_elim;[exact image|].
 match goal with |-derives (?H::?K) _=>pose(more:=ArithmeticSourceModelWitnesses.under_binder G H);pose(eq0:=here K H);pose(J:=H::K)end.
 unfold shift_formula;rewrite ArithmeticFusedSelectedTypedMark.row_ren,!ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ value)as val;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in val.
 assert(actual:derives J(endpoint(rm S Y)(rn S m)(rn S D)(lam(Var 0)(rn S body))(rn S A))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ val)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ val)]];eqs. }
 eapply(literal_declaration _(rx S X)(rn S Z)(rn S n)(rn S D)(rn S A)(rn S f)(rn S B)(rn S t)(rn S W)(rn S g)(rn S fl)(rn S b)
 (rn S m)(rn S D)(Var 0)(rn S body)(rm S Y)(rr S box)(rr S box1)).
 all: try first[exact actual|lift more cfg conditions_rename|lift more my conditions_rename|lift more tb ArithmeticFusedSelectedTypedMarkTable.model_ren|
 lift more machine ArithmeticCheckerFacts.model_rename|lift more machine1 ArithmeticCheckerFacts.model_rename|
 lift more chosen ArithmeticFusedOccurrenceCopyChoice.picked_ren|lift more lhs ArithmeticFusedOccurrenceCopyChoice.picked_ren].
 pose proof(more _ app_row)as row0;rewrite ArithmeticFusedSelectedTypedMark.row_ren,!ArithmeticBinaryConstructors.binary_rename in row0;unfold tag in row0;rewrite !ArithmeticCallSyntax.pair_rename in row0;exact row0.
Qed.

(** The earlier retained application is the later input in both term and
    mark. Its original operator selects the earlier operand. The read of that
    operand names a typed normal endpoint. The literal child supplies both prices. *)
Theorem at_two_firings G X Z P w K F T R budget v ctrl k E D fn x U o W parent Y I script finish
 p q d old (s r:fs) L C amount flag d1 old1 (s1 r1:fs) L1 C1 amount1 flag1 pol f B t fl b i j z
 (n:=s 1)(A:=r 2)(m:=s1 1)(Q:=obs X)(M:=dst F T R)(cb:=tables p s r d C)(cb1:=tables p s1 r1 d1 C1)
 (res:sup G Q K M F T R budget v ctrl)(paid:derives G(clock Q K M F v ctrl(ord Q)))
 (scene0:derives G(scene Q F v ctrl n k E D(lam A(r 3))))(caller:derives G(orig X(Succ n)E fn x U o))
 (weak:derives G(link k(pi A W)(pi(o 0)(o 1))))(cash:derives G(funded v K))(ih:past G M parent)(low:derives G(Le(Succ(o 3))parent))
 (origin:derives G(ArithmeticDevelopedFiringOrigin.point X Z P w p(vertex m(appl s1)(lab s1))i j z))
 (depth:derives G(Eq(z 0)(Succ n)))(context:derives G(Eq(z 1)E))(addr:derives G(Eq(z 6)(app fn x)))
 (first:frame G p old s d r L)(align:derives G(ArithmeticUniformSweepBetaSource.align s r))(cp:derives G(cert(worker p s r d)C amount flag))
 (decl:derives G(signed X Z n D(lam A(r 3))(pi A W)(r 4)))(body:derives G(Eq(r 3)(app f(lam B t))))
 (bodymark:derives G(Eq(r 11)(tag(s1 10)fl b)))(lhs:derives G(pick cb Zero f))
 (clock0:derives G(Eq n m))(placed:derives G(Eq(r 9)(appl s1)))(stamped:derives G(Eq amount(lab s1)))
 (mi:derives G(conditions I))(known:derives G(read I n(r 6)script finish))(my:derives G(conditions Y))(value:derives G(endpoint Y n D finish A))
 (edges1:derives G(ArithmeticUniformSweepProvenance.call_edges q old1 s1 r1))
 (site:ArithmeticUniformSweepSite.site G(graded request pol)p q d1(ArithmeticRankedRedexProgram.Application old1)s1(r1 9))
 (call1:derives G(ArithmeticUniformSweepProvenance.call(graded request pol)p d1 old1 s1 r1))
 (second:frame G p old1 s1 d1 r1 L1)(cp1:derives G(cert(worker p s1 r1 d1)C1 amount1 flag1))
 (chosen:derives G(pick cb1 Zero(r1 3)))
 (ms:derives G(rank(src X)))(bi:derives G(Le i(level p)))(bj:derives G(Le j(level p))):
 derives G(rd(pars p)m(r1 9)amount1 i j).
Proof.
 pose(cfg:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ first).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ first).
 pose(act:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ first cp).
 pose(act1:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ second cp1).
 assert(copy:derives G(move cb Zero(r 6)(r 7)(app f(lam B t))(tag(s1 10)fl b)(appl s1)(lab s1))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ act))]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ act))]];eqs. }
 pose(children:=and_right _ _ _ (ArithmeticOccurrenceCopyDescent.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ act)copy)).
 pose(left_at:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ (and_left _ _ _ act)(and_left _ _ _ children)lhs).
 pose(left_term:=and_left _ _ _ left_at).
 assert(start:derives G(read I m(s1 2)script finish))by(eapply ArithmeticFactTransport.transport;[|exact known];eqs).
 pose(fq:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 site))).
 pose(left_edge:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edges1))).
 pose(image:=after_operator G I q cb1 m(s1 2)(r1 2)(r1 3)script finish mi fq left_edge chosen start).
 assert(outer:derives G(signed X Z n D(lam A(r 3))(pi A W)(bind(s 6)(r 14)(r 10)(r 11)))).
 {apply and_intro;[exact(and_left _ _ _ decl)|];pose(mark:=and_left _ _ _ view);eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ decl)];eqs. }
 pose(rows:=binder_row _ _ _ _ _ _ _ _ _ _ _ _ outer).
 assert(app_row:derives G(node X Z(Succ n)(xt D A)(app f(lam B t))W(tag(s1 10)fl b)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ rows)];eqs).
 pose(right:=literal_from_image G X Z n D A f B t W(s1 10)fl b n Y finish(r1 3)cb cb1 cfg(and_left _ _ _ decl)
   (and_left _ _ _ (and_left _ _ _ act))(and_left _ _ _ (and_left _ _ _ act1))app_row lhs my value image chosen).
 pose(issued:=at_issue res paid scene0 caller weak cash ih low P w p(vertex m(appl s1)(lab s1))i j z origin depth context addr (and_left _ _ _ rows)(and_left _ _ _ decl)right).
 assert(guard:derives G(sel p(Succ n)(app f(lam B t))(tag(s1 10)fl b)(s 7))).
 {pose(rate:=and_left _ _ _ align);eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact view];eqs. }
 pose(gd:=and_right _ _ _ (ArithmeticSelectedStampViews.application G(ArithmeticUniformStampObservers.guard_size p)(p 9)(ArithmeticOffsetShiftEnvelopes.limit(p 1))(p 6)(Succ n)Zero f(lam B t)fl b(s1 10)(s 7)ltac:(field bk)guard)).
 assert(arg:ArithmeticDevelopedEnclosingRetainedLift.argument G(pars p)(p 1)(p 3)d n(r 6)(r 7)(s 7)(r 8)).
 {constructor;[field bk|exact(and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ first)))|field bk|exact(ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ first)]. }
 pose(site_rows:=ArithmeticUniformSweepChildren.rows G p false old1 s1 bk(ArithmeticUniformSweepSite.parent site)(ArithmeticUniformSweepSite.checked site)).
 pose(input:=ArithmeticDevelopedEnclosingRetainedLift.at_copy G(pars p)(p 1)(p 3)d n(r 6)(r 7)(s 7)(r 8)cb p Zero(Succ n)(src X)(Succ n)(lam B t)b i j
   p(s1 0)m(s1 3)(s1 5)(s1 7)(s1 8)arg(and_left _ _ _ act)bk ms bk issued(and_right _ _ _ children)gd(and_right _ _ _ site_rows)).
 pose(grid:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled site)).
 pose(right_edge:=and_right _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ call1)).
 pose(head:=ArithmeticDevelopedLambdaFlow.sweep G(ArithmeticLiftedPassStorage.fields p)m(s1 3)(s1 5)(r1 6)(r1 7)
   ltac:(field grid)right_edge(ArithmeticDevelopedSelectedBody.shape_of_read _ _ _ _ _ _ _ input)).
 pose(eq1:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ (and_left _ _ _ act1)(and_right _ _ _ act1)chosen).
 pose(pay:=ArithmeticFusedOccurrenceCopyDeep.at_argument _ _ _ _ _ _ _ _ call1).
 assert(ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key request true p m(s1 3)(s1 5)i j))by(apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda;exact input).
 pose(out:=ArithmeticFusedOccurrenceCopyRequests.use _ _ _ _ _ _ _ _ _ _ _ pay bi bj ask).
 eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[exact(and_left _ _ _ eq1)|exact(and_right _ _ _ eq1)|].
 exact(imp_elim _ _ _ out head).
Qed.
End ArithmeticDevelopedLiteralBodyRight.
Print Assumptions ArithmeticDevelopedLiteralBodyRight.binder_row.
Print Assumptions ArithmeticDevelopedLiteralBodyRight.own_grades.
Print Assumptions ArithmeticDevelopedLiteralBodyRight.typed_identity.
Print Assumptions ArithmeticDevelopedLiteralBodyRight.literal_declaration.
Print Assumptions ArithmeticDevelopedLiteralBodyRight.at_issue.
Print Assumptions ArithmeticDevelopedLiteralBodyRight.after_operator.
Print Assumptions ArithmeticDevelopedLiteralBodyRight.at_two_firings.
