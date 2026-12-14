(** Book the original operand itself on the registered application's pass.
    Its cap, grade, flag and label are read from the real right child. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopeViews ArithmeticBinaryConstructors
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps
 ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepWitness ArithmeticUniformHistoryStamp ArithmeticUniformSweepInduction
 ArithmeticUniformSweepChildren ArithmeticUniformSweepNodeFrame ArithmeticUniformRankedNodes ArithmeticRankedRedexCases ArithmeticRankedRedexProgram
 ArithmeticRankedSubstitutionNodeData ArithmeticFusedSelectedOriginRules ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedLive ArithmeticLiftedPassStorage
 ArithmeticDevelopedBookedChart ArithmeticDevelopedBookedRead ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedRead ArithmeticDevelopedCompactPackage
 ArithmeticSubstitutionCrossModel ArithmeticFactTransport ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRestoredClassifier ArithmeticFusedMarkedCallerReturn
 ArithmeticTypedEnvironmentSyntax ArithmeticRankStampNodes ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedOperandNeutralChildren ArithmeticFusedOperandScene ArithmeticFusedOperandStamp
 ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedCompactVariableOrigin ArithmeticWorkerBodyLabelledLambda ArithmeticTypingRowDescent
 ArithmeticTypingOffsetParameters ArithmeticRankStampShiftFrame.
Module ArithmeticDevelopedPhysicalOperandSource.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation window:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation tbl:=ArithmeticParallelPassBounds.ready.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation gate:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation booked:=ArithmeticDevelopedBookedChart.booked. Local Abbreviation value:=ArithmeticProjectedRawInput.value.
Local Abbreviation offer:=ArithmeticDevelopedBookedRead.offer. Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation lex:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation app:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation source:=ArithmeticRankedRedexCases.source. Local Abbreviation stamp:=ArithmeticRankedRedexCases.stamp.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.

Lemma right_child G p q d red s y (call:site G lex p q d(app red)s y)(store:derives G(ready p q))
 (space:derives G(Le(s 0)(p 2))):derives G(booked p q(s 0)(s 1)(s 3)(s 5)(s 7)(s 8)).
Proof.
 pose(payment:=ArithmeticUniformSweepSite.supplied0 call);pose(models:=and_left _ _ _ payment).
 pose(ranks:=ArithmeticUniformSweepChildren.rows G p false red s models(ArithmeticUniformSweepSite.parent call)(ArithmeticUniformSweepSite.checked call)).
 pose(origins:=ArithmeticFusedSelectedOriginRules.descend G p q d false red s y call).
 assert(child:derives G(ArithmeticUniformSweepWitness.tracked lex p(s 0)(s 1)(s 3)(s 5)(s 7)(s 8))).
 { apply and_intro;[exact(and_right _ _ _ ranks)|exact(and_right _ _ _ origins)]. }
 pose(scopes:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode(p 1)(p 3)(s 1)(s 2)(s 3)(and_left _ _ _ models)
    (ArithmeticUniformSweepSite.source_scoped call)).
 pose(scope:=and_right _ _ _ scopes).
 apply and_intro;[exact store|apply and_intro;[apply and_intro|exact(and_intro _ _ _ scope child)]].
 - apply and_intro;[exact models|apply and_intro;[field payment|apply and_intro;[exact space|field payment]]].
 - apply and_intro;[exact(ArithmeticUniformSweepSite.enabled call)|exact(ArithmeticUniformHistoryStamp.pack G lex p(s 0)(s 1)(s 3)(s 5)(s 7)(s 8)scope child)].
Qed.

(** A copied operand may have any grade. The parent supplies the grade,
    local provenance and good tree required by the same finite clock. *)
Lemma from_booking G K R P e mid len v pass p cap n y mark grade flag k u x result
 (q:=sh(dst v)pass)(row0:derives G(booked p q cap n y mark grade flag))
 (tree:derives G(good R p n y mark))
 (paid:window G e mid len v)(tab:derives G(tbl(dst v)pass))(nn:derives G(Le n (src mid)))
 (raw:value G(src mid) n k u x y )(time:derives G(Le cap len))(perm:derives G(gate P p q))(alg:rules(clocked R P))
 (mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))(go:offer G K n k u x y result):derives G result.
Proof.
 eapply(ArithmeticDevelopedProjectedHistory.walk G e mid len v pass n k u x y result paid tab nn raw).
 intros J f z H ext tr;unfold dst in tr;rewrite ArithmeticTermTowerBounds.iterate_rename in tr.
 pose(win:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ ext paid).
 pose(raw1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f ext raw);rewrite ArithmeticProjectedNormalSweeps.source_ren in raw1.
 pose proof(ext _ row0)as base;rewrite ArithmeticDevelopedBookedChart.booked_ren in base.
 pose(eq:=ArithmeticDevelopedBookedRead.control f v pass);rewrite(ArithmeticDevelopedBookedRead.booked_control _ _ _ _ _ _ _ _ _ eq)in base.
 pose proof(ext _ perm)as access;rewrite ArithmeticUniformSweepSite.allowed_ren,(ArithmeticDevelopedBookedRead.gate_control _ _ _ _ eq)in access.
 eapply(ArithmeticDevelopedProjectedRead.row_with J(rename_parameters f K)R P _(moved f mid)(rn f len)(rn f v)(act f pass)(rr f p)
  (rn f n )(rn f k)(rn f u)(rn f x)(rn f y )z H(rn f cap )(rn f mark )(rn f grade )(rn f flag )_ win).
 - pose proof(ext _ tab)as t;rewrite ArithmeticParallelPassBounds.ready_rename in t;unfold dst in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
 - pose proof(ext _ nn)as t;cbn[rename_formula]in t;rewrite ArithmeticProjectedNormalSweeps.source_ren in t;exact t.
 - exact raw1.
 - exact tr.
 - exact alg.
 - field base.
 - field base.
 - exact(ext _ time).
 - exact access.
 - field base.
 - lift ext tree ArithmeticFusedOccurrenceCopyTreeLive.good_ren.
 - lift ext mk conditions_rename.
 - lift ext fund ArithmeticDevelopedCompactPackage.funded_ren.
 - intros L g h next received;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in received;repeat rewrite rename_term_comp in received.
  exact(go L _ h(rn g z)(ArithmeticSourceStageSelection.compose _ _ _ _ _ ext next)received).
Qed.

Theorem at_node G K R P e mid len v pass p d red s out k u x result
 (q:=sh(dst v)pass)(call:site G lex p q d(app red)s out)(store:derives G(ready p q))(space:derives G(Le(s 0)(p 2)))
 (parent:derives G(good R p(s 1)(source(app red)s)(stamp(app red)s)))
 (paid:window G e mid len v)(tab:derives G(tbl(dst v)pass))(nn:derives G(Le(s 1)(src mid)))
 (raw:value G(src mid)(s 1)k u x(s 3))(time:derives G(Le(s 0)len))(perm:derives G(gate P p q))(alg:rules(clocked R P))
 (mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))(go:offer G K(s 1)k u x(s 3)result):derives G result.
Proof.
 pose(row0:=right_child G p q d red s out call store space).
 assert(tree:derives G(good R p(s 1)(s 3)(s 5))).
 { eapply and_right;eapply(ArithmeticFusedOccurrenceCopyTreeLive.children G R p false false(s 1)(s 2)(s 3)(s 4)(s 5)(ArithmeticRankedRedexCases.grade(app red)s)Zero).
   destruct red;exact parent. }
 exact(from_booking G K R P e mid len v pass p (s 0)(s 1)(s 3)(s 5)(s 7)(s 8) k u x result row0 tree paid tab nn raw time perm alg mk fund go).
Qed.

Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation copied W T k u t y := (fact T (Succ W) Substitute [k;u;t;y]).
Local Ltac same_fields := repeat first [split | apply eq_reflexivity | assumption | exact tt].

(** Buy the raw row from the two original typing judgments. The substitution
    already recorded by the copy determines the purchased value uniquely. *)
Lemma typed_copy G Q H B n k D E u V x U y W T result
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(cover:derives G(ArithmeticFusedMarkedCallerReturn.covers H Q))
 (replace:derives G(ty Q n D u V))(operand:derives G(ty Q(Succ n)E x U))
 (cut:derives G(Le k n))(room:derives G(Le(normal_bound Q)B))
 (mt:derives G(model W T(Succ W)))(copy:derives G(copied W T k u x y))
 (go:forall J f,mv G J f->value J(rn f B)(rn f n)(rn f k)(rn f u)(rn f x)(rn f y)->derives J(rename_formula f result)):derives G result.
Proof.
 pose(scopes:=ArithmeticDevelopedRestoredClassifier.term_scopes G Q H).
 eapply(ArithmeticProjectedRawInput.observe G B n k u x result).
 - exists(syntax_bound H),(syntax_table H);split;[exact(original_model _ _ mh)|exact(and_left _ _ _ (scopes n D u V mq mh cover replace))].
 - exists(syntax_bound H),(syntax_table H);split;[exact(original_model _ _ mh)|exact(and_left _ _ _ (scopes(Succ n)E x U mq mh cover operand))].
 - exact cut.
 - exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q n D u V 0 replace)room).
 - exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q n D u V 2 replace)room).
 - exact(transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q(Succ n)E x U 2 operand)room).
 - intros J f z more [R mr subst0 scoped bound].
   pose(eq0:=ArithmeticSubstitutionCrossModel.unique J _ R (rn f W)(rn f T)(rn f k)(rn f u)(rn f x)z(rn f y)
      mr ltac:(lift more mt model_rename)subst0 ltac:(lift more copy fact_rename)).
   eapply(go J f more);refine(ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ R mr _ _ _).
   + eapply ArithmeticFactTransport.transport;[|exact subst0];same_fields.
   + destruct scoped as [I [L [ml scz]]];exists I,L;split;[exact ml|eapply ArithmeticFactTransport.transport;[|exact scz];same_fields].
   + eapply left_equality;[exact eq0|exact bound].
Qed.

Theorem at_source G Q H K R P e mid len v pass p d red s out k D E u V x U W T result
 (q:=sh(dst v)pass)(call:site G lex p q d(app red)s out)(store:derives G(ready p q))(space:derives G(Le(s 0)(p 2)))
 (parent:derives G(good R p(s 1)(source(app red)s)(stamp(app red)s)))
 (paid:window G e mid len v)(tab:derives G(tbl(dst v)pass))(time:derives G(Le(s 0)len))(perm:derives G(gate P p q))(alg:rules(clocked R P))
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(cover:derives G(ArithmeticFusedMarkedCallerReturn.covers H Q))
 (replace:derives G(ty Q(s 1)D u V))(operand:derives G(ty Q(Succ(s 1))E x U))
 (cut:derives G(Le k(s 1)))(room:derives G(Le(normal_bound Q)(src mid)))
 (mt:derives G(model W T(Succ W)))(copy:derives G(copied W T k u x(s 3)))
 (mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))(go:offer G K(s 1)k u x(s 3)result):derives G result.
Proof.
 pose(row0:=right_child G p q d red s out call store space).
 assert(tree:derives G(good R p(s 1)(s 3)(s 5))).
 { eapply and_right;eapply(ArithmeticFusedOccurrenceCopyTreeLive.children G R p false false(s 1)(s 2)(s 3)(s 4)(s 5)(ArithmeticRankedRedexCases.grade(app red)s)Zero).
   destruct red;exact parent. }
 pose(nn:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q(s 1)D u V 0 replace)room).
 eapply(typed_copy G Q H(src mid)(s 1)k D E u V x U(s 3)W T result mq mh cover replace operand cut room mt copy).
 intros J f more val;rewrite ArithmeticProjectedNormalSweeps.source_ren in val.
 pose(eq:=ArithmeticDevelopedBookedRead.control f v pass).
 pose proof(more _ row0)as live;rewrite ArithmeticDevelopedBookedChart.booked_ren,
   (ArithmeticDevelopedBookedRead.booked_control _ _ _ _ _ _ _ _ _ eq)in live.
 pose proof(more _ perm)as access;rewrite ArithmeticUniformSweepSite.allowed_ren,
   (ArithmeticDevelopedBookedRead.gate_control _ _ _ _ eq)in access.
 eapply(from_booking J(rename_parameters f K)R P _(moved f mid)(rn f len)(rn f v)(act f pass)(rr f p)
   (rn f(s 0))(rn f(s 1))(rn f(s 3))(rn f(s 5))(rn f(s 7))(rn f(s 8))(rn f k)(rn f u)(rn f x)_ live).
 - lift more tree ArithmeticFusedOccurrenceCopyTreeLive.good_ren.
 - exact(ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more paid).
 - pose proof(more _ tab)as t;rewrite ArithmeticParallelPassBounds.ready_rename in t;unfold dst in t;rewrite ArithmeticTermTowerBounds.iterate_rename in t;exact t.
 - pose proof(more _ nn)as t;change(derives J(Le(rn f(s 1))(rn f(src mid))))in t;rewrite ArithmeticProjectedNormalSweeps.source_ren in t;exact t.
 - exact val.
 - exact(more _ time).
 - exact access.
 - exact alg.
 - lift more mk conditions_rename.
 - lift more fund ArithmeticDevelopedCompactPackage.funded_ren.
 - intros L g h z next read;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in read.
   exact(go L _ h z(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)read).
Qed.

Local Abbreviation target := ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation mixture := ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation resources := ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.

(** The application's strictly earlier source judgment types the normal
    endpoint returned by the booked operand. The physical operand retains
    its separate raw value and its entire read clock. *)
Theorem at_endpoint G Q H K R P e mid len v pass p d red s out k D E u V x U W T F T0 R0 budget w r j fn X B ca av cb bv tr hc ha dom cd A grade index result
 (M:=target F T0 R0)(q:=sh(dst v)pass)(call:site G lex p q d(app red)s out)(store:derives G(ready p q))(space:derives G(Le(s 0)(p 2)))
 (parent:derives G(good R p(s 1)(source(app red)s)(stamp(app red)s)))
 (paid:window G e mid len v)(tab:derives G(tbl(dst v)pass))(time:derives G(Le(s 0)len))(perm:derives G(gate P p q))(alg:rules(clocked R P))
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(cover:derives G(ArithmeticFusedMarkedCallerReturn.covers H Q))
 (replace:derives G(ty Q(s 1)D u V))(original:derives G(mixture Q M j(Succ(s 1))E fn x X U B ca av cb bv tr hc ha))
 (cut:derives G(Le k(s 1)))(room:derives G(Le(normal_bound Q)(src mid)))
 (mt:derives G(model W T(Succ W)))(copy:derives G(copied W T k u x(s 3)))
 (fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (rs:resources G Q K M F T0 R0 budget w r)(prev:derives G(ArithmeticFusedOperandStamp.row Q K M F w r j))
 (loc:derives G(ArithmeticFusedOperandScene.scene Q F w r(s 1)k E D u))(fit:derives G(Le j(ArithmeticTypingRowDescent.carrier Q)))
 (domain:derives G(row K(s 1)k u U dom cd A))(sort0:derives G(ArithmeticWorkerBodyLabelledLambda.sorted M(s 1)D A grade index))
 (go:forall J f h z,mv G J f->derives J(row(rename_parameters f K)(rn f(s 1))(rn f k)(rn f u)(rn f x)(rn f(s 3))h z)->
    derives J(typed(rename_parameters f M)(rn f(s 1))(rn f D)z(rn f A))->derives J(rename_formula f result)):derives G result.
Proof.
 pose(child:=and_left _ _ _ (and_right _ _ _ original)).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs).
 eapply(at_source G Q H K R P e mid len v pass p d red s out k D E u V x U W T result call store space parent paid tab time perm alg
   mq mh cover replace(and_left _ _ _ (and_left _ _ _ child))cut room mt copy mk fund).
 intros J f h z more read;eapply(go J f h z more read).
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more rs).
 apply and_intro.
 - eapply(ArithmeticFusedOperandNeutralChildren.operand J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f M)
    (ArithmeticTypingOffsetParameters.rename_parameters f F)(rn f T0)(rn f R0)(rn f budget)(rn f w)(rr f r)(rn f j)(rn f(s 1))(rn f k)(rn f E)(rn f D)
    (rn f u)(rn f x)(rn f U)(rn f(s 3))h z(rn f dom)(rn f cd)(rn f A)(rn f grade)(rn f index)rs1).
   + lift more prev ArithmeticFusedOperandStamp.row_ren.
   + lift more loc ArithmeticFusedOperandScene.scene_ren.
   + exact(more _ fit).
   + lift more child ArithmeticFusedPathDeclarationApplicationSource.observed_ren.
   + exact read.
   + lift more domain ArithmeticCapturedBinderRows.row_ren.
   + lift more sort0 ArithmeticWorkerBodyLabelledLambda.sorted_rename.
 - exact(ArithmeticFusedPathDeclarationSortRanks.normal _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.compact rs1)
    (ArithmeticFusedPathDeclarationProductRanks.normal rs1)(ArithmeticFusedPathDeclarationProductRanks.ksize rs1)(ArithmeticFusedPathDeclarationProductRanks.paid rs1)read).
Qed.
End ArithmeticDevelopedPhysicalOperandSource.
Print Assumptions ArithmeticDevelopedPhysicalOperandSource.right_child.
Print Assumptions ArithmeticDevelopedPhysicalOperandSource.at_node.
Print Assumptions ArithmeticDevelopedPhysicalOperandSource.typed_copy.
Print Assumptions ArithmeticDevelopedPhysicalOperandSource.at_source.
Print Assumptions ArithmeticDevelopedPhysicalOperandSource.at_endpoint.
