(** Recover the original substitution row and the restored caller domain
    in the same compact checker that reads the booked operand. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBinderRows ArithmeticCapturedBetaEndpoint
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedMarkedCallerReturn ArithmeticFusedMarkedCalleeHistory ArithmeticFusedZeroHead ArithmeticRankStampNodes
 ArithmeticDevelopedRestoredClassifier ArithmeticDevelopedRestoredRead ArithmeticDevelopedPhysicalOperandSource ArithmeticDevelopedCompactPackage
 ArithmeticDevelopedGapPrice ArithmeticProjectedRawInput ArithmeticDevelopedRegisteredTyping ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks
 ArithmeticFusedSymbolicDeclarationRead ArithmeticDevelopedRootOperand ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticDevelopedCertifiedShift ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticDomainSyntax ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticUniformSweepSite ArithmeticLiftedPassStorage ArithmeticFusedSelectedOrigins ArithmeticParallelPassBounds
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyTreeLive ArithmeticUniformSweepProvenance ArithmeticProjectedSweepWindow
 ArithmeticTypedSourceParallelContractum ArithmeticDevelopedBookedRead ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticTypingRowDescent ArithmeticWorkerBodyLabelledLambda ArithmeticFusedOperandNeutralChildren
 ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticFusedPathDeclarationSortRanks.
Module ArithmeticDevelopedPhysicalOperandDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn := rename_term.
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation pi := (binary TPi).
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation grant := ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation funded := ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation covers := ArithmeticFusedMarkedCallerReturn.covers.
Local Ltac equal_fields := repeat first[split|apply eq_reflexivity|assumption|exact tt].
Local Opaque ArithmeticTermTowerBounds.iterate.

(** The recovered domain may have been read in a much larger checker.
    Only its actual raw value is taken from that checker. The new script
    is purchased at the original typing width. *)
Lemma in_checker G Q H K v n k D E u V U S A W T result
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(mk:derives G(conditions K))(wide:derives G(covers H Q))
 (replace:derives G(ty Q n D u V))(form:derives G(ty Q(Succ n)E U S))(normal:derives G(nf H n A))
 (cut:derives G(Le k n))(room:derives G(Le(normal_bound Q)v))(pay:derives G(funded v K))
 (mr:derives G(model W T(Succ W)))(copy:derives G(fact T(Succ W)Substitute[k;u;U;A]))
 (go:ArithmeticDevelopedGapPrice.output G K n k u U A result):derives G result.
Proof.
 pose(nn:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q n D u V 0 replace)room).
 eapply(ArithmeticDevelopedPhysicalOperandSource.typed_copy G Q H v n k D E u V U S A W T result mq mh wide replace form cut room mr copy).
 intros J f more raw;pose proof(more _ pay)as money;rewrite ArithmeticDevelopedCompactPackage.funded_ren in money.
 eapply(ArithmeticDevelopedGapPrice.fixed J(rename_parameters f K)(rename_parameters f H)(rn f v)(rn f n)(rn f k)(rn f u)(rn f U)(rn f A)_
   ltac:(lift more mk conditions_rename)ltac:(lift more mh conditions_rename)ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename)).
 - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone _ 850);lia|exact(and_left _ _ _ money)].
 - eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone _ 850);lia|exact(and_right _ _ _ money)].
 - exact(more _ nn).
 - exact raw.
 - intros L g d next rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rd.
   exact(go L _ d(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)rd).
Qed.

(** The weakening identifies the original product. Its domain gets the
    same checker K as the operand's read, at any original cutoff k. *)
Theorem from_product G Q H K v n k D E u op U V A B S result
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(mk:derives G(conditions K))(wide:derives G(covers H Q))
 (cash:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius(normal_bound Q)H))
 (replace:derives G(ty Q n D u(pi A B)))(caller:derives G(ty Q(Succ n)E op(pi U V)))(form:derives G(ty Q(Succ n)E U S))
 (cut:derives G(Le k n))(wk:derives G(ArithmeticDevelopedCertifiedShift.witnessed k(pi A B)(pi U V)))
 (room:derives G(Le(normal_bound Q)v))(pay:derives G(funded v K))
 (go:ArithmeticDevelopedGapPrice.output G K n k u U A result):derives G result.
Proof.
 pose(product:=ArithmeticDevelopedRestoredRead.purchase G Q H n k D E u op U V A B mq mh wide cash replace caller cut wk).
 pose(np:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G Q H n D u(pi A B)mq mh(and_left _ _ _ wide)(and_right _ _ _ wide)replace).
 pose(normal:=ArithmeticFusedZeroHead.first G H ArithmeticBinaryConstructors.PiNode n A B mh np).
 eapply(ArithmeticDevelopedRestoredRead.open_rows G H n k u U V A B result mh product).
 intros J f ur da db more shift domain cod.
 pose proof(more _ replace)as repl;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in repl.
 eapply(in_checker J(rename_parameters f Q)(rename_parameters f H)(rename_parameters f K)(rn f v)(rn f n)(rn f k)(rn f D)(rn f E)(rn f u)
    (pi(rn f A)(rn f B))(rn f U)(rn f S)(rn f A)(rn f(syntax_bound H))(rn f(syntax_table H))_
    ltac:(lift more mq conditions_rename)ltac:(lift more mh conditions_rename)ltac:(lift more mk conditions_rename)
    ltac:(pose proof(more _ wide)as cover;unfold covers in cover;cbn[rename_formula]in cover;rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren in cover;exact cover)repl ltac:(lift more form ArithmeticTypedEnvironmentSyntax.typing_rename)
    ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename)(more _ cut)(more _ room)
    ltac:(lift more pay ArithmeticDevelopedCompactPackage.funded_ren)(original_model _ _ ltac:(lift more mh conditions_rename))(and_left _ _ _ domain)).
 intros L g d next rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rd.
 exact(go L _ d(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)rd).
Qed.

Local Abbreviation ctrl := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source.
Local Abbreviation app := ArithmeticRankedRedexProgram.Application.
Local Abbreviation lex := ArithmeticFusedSelectedOrigins.motive.

(** The lexical grant supplies the replacement judgment and both copy
    models. The root reconstruction supplies the original argument typing
    and the actual copied term and label consumed by this application. *)
Theorem at_root G X Z P w B U D V T oh th H K R gate e mid len v pass p d red s out E x A mark result
 (q:=ctrl(dst v)pass)(call:ArithmeticUniformSweepSite.site G lex p q d(app red)s out)
 (store:derives G(ArithmeticLiftedPassStorage.ready p q))(space:derives G(Le(s 0)(p 2)))
 (parent:derives G(ArithmeticFusedOccurrenceCopyTreeLive.good R p(s 1)(ArithmeticRankedRedexCases.source(app red)s)(ArithmeticRankedRedexCases.stamp(app red)s)))
 (paid:ArithmeticProjectedSweepWindow.paid G e mid len v)(tab:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))
 (time:derives G(Le(s 0)len))(perm:derives G(ArithmeticUniformSweepSite.allowed gate p q))
 (alg:ArithmeticUniformSweepProvenance.rules(ArithmeticFusedOccurrenceCopyPolicy.observed R gate))
 (gr:derives G(grant X Z P w B U D V T oh th))(level:derives G(ArithmeticDevelopedSourcePolicy.depth w))(depth:derives G(Eq(w 3)(s 1)))
 (arg:derives G(ArithmeticDevelopedRootOperand.input X w E x A mark(s 3)(s 5)))
 (cut:derives G(Le(w 4)(w 3)))(room:derives G(Le(normal_bound(obs X))(src mid)))
 (mh:derives G(conditions H))(wide:derives G(covers H(obs X)))(mk:derives G(conditions K))(fee:derives G(funded v K))
 (go:ArithmeticDevelopedBookedRead.offer G K(s 1)(w 4)(w 5)x(s 3)result):derives G result.
Proof.
 pose(op:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ gr)).
 pose(child:=and_left _ _ _ (and_left _ _ _ arg)).
 pose(original:=transitivity _ _ _ _ level(successor G _ _ depth)).
 assert(models:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field gr).
 eapply(ArithmeticDevelopedPhysicalOperandSource.at_source G(obs X)H K R gate e mid len v pass p d red s out(w 4)D E(w 5)V x A(w 8)(w 9)result
  call store space parent paid tab time perm alg ltac:(field gr)mh wide).
 - eapply ArithmeticFactTransport.transport;[|exact op];equal_fields.
 - eapply ArithmeticFactTransport.transport;[|exact child];equal_fields.
 - eapply right_equality;[exact depth|exact cut].
 - exact room.
 - exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ models))).
 - exact(and_left _ _ _ (and_right _ _ _ arg)).
 - exact mk.
 - exact fee.
 - exact go.
Qed.

(** At a registered application, buy both the original operand row and the
    domain row needed to type its read endpoint, in the very same checker.
    The domain formation is the one in the original application rule. *)
Theorem at_application G Q H K R gate e mid len v pass p d red s out k D E u fn x X U V A B W T F T0 R0 budget w r j ca av cb bv tr hc ha result
 (M:=ArithmeticFusedSymbolicOffsetRoot.target F T0 R0)(q:=ctrl(dst v)pass)
 (call:ArithmeticUniformSweepSite.site G lex p q d(app red)s out)(store:derives G(ArithmeticLiftedPassStorage.ready p q))(space:derives G(Le(s 0)(p 2)))
 (parent:derives G(ArithmeticFusedOccurrenceCopyTreeLive.good R p(s 1)(ArithmeticRankedRedexCases.source(app red)s)(ArithmeticRankedRedexCases.stamp(app red)s)))
 (paid:ArithmeticProjectedSweepWindow.paid G e mid len v)(tab:derives G(ArithmeticParallelPassBounds.ready(dst v)pass))
 (time:derives G(Le(s 0)len))(perm:derives G(ArithmeticUniformSweepSite.allowed gate p q))(alg:ArithmeticUniformSweepProvenance.rules(ArithmeticFusedOccurrenceCopyPolicy.observed R gate))
 (mq:derives G(conditions Q))(mh:derives G(conditions H))(wide:derives G(covers H Q))(cash:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius(normal_bound Q)H))
 (replace:derives G(ty Q(s 1)D u(pi A B)))(original:derives G(ArithmeticFusedPathDeclarationApplicationSource.mixture Q M j(Succ(s 1))E fn x X U V ca av cb bv tr hc ha))
 (cut:derives G(Le k(s 1)))(room:derives G(Le(normal_bound Q)(src mid)))(width:derives G(Le(normal_bound Q)v))
 (wk:derives G(ArithmeticDevelopedCertifiedShift.witnessed k(pi A B)(pi U V)))
 (mt:derives G(model W T(Succ W)))(copy:derives G(fact T(Succ W)Substitute[k;u;x;s 3]))(pay:derives G(funded v K))
 (rs:ArithmeticFusedPathDeclarationProductRanks.resources G Q K M F T0 R0 budget w r)(prev:derives G(ArithmeticFusedOperandStamp.row Q K M F w r j))
 (loc:derives G(ArithmeticFusedOperandScene.scene Q F w r(s 1)k E D u))(fit:derives G(Le j(ArithmeticTypingRowDescent.carrier Q)))
 (sort0:derives G(ArithmeticWorkerBodyLabelledLambda.sorted M(s 1)D A ca av))
 (go:forall J f h z,mv G J f->derives J(row(rename_parameters f K)(rn f(s 1))(rn f k)(rn f u)(rn f x)(rn f(s 3))h z)->
   derives J(ArithmeticFusedCompactVariableOrigin.typed(rename_parameters f M)(rn f(s 1))(rn f D)z(rn f A))->derives J(rename_formula f result)):derives G result.
Proof.
 pose(child:=and_left _ _ _ (and_right _ _ _ original)).
 pose(caller:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ original))).
 pose(form:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ original)))).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact rs).
 eapply(ArithmeticDevelopedPhysicalOperandSource.at_source G Q H K R gate e mid len v pass p d red s out k D E u(pi A B)x U W T result
  call store space parent paid tab time perm alg mq mh wide replace(and_left _ _ _ (and_left _ _ _ child))cut room mt copy mk pay).
 intros J f h z more rd.
 pose proof(more _ wide)as cover;unfold covers in cover;cbn[rename_formula]in cover;rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren in cover.
 pose proof(more _ wk)as link;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in link.
 pose proof(more _ replace)as repl;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in repl.
 pose proof(more _ caller)as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in op.
 eapply(from_product J(rename_parameters f Q)(rename_parameters f H)(rename_parameters f K)(rn f v)(rn f(s 1))(rn f k)(rn f D)(rn f E)
   (rn f u)(rn f fn)(rn f U)(rn f V)(rn f A)(rn f B)(rn f(unary TSort ca))_ ltac:(lift more mq conditions_rename)
   ltac:(lift more mh conditions_rename)ltac:(lift more mk conditions_rename)cover ltac:(lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
   repl op ltac:(lift more form ArithmeticTypedEnvironmentSyntax.typing_rename)(more _ cut)link(more _ width)ltac:(lift more pay ArithmeticDevelopedCompactPackage.funded_ren)).
 intros L g cd last dom;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in dom.
 pose(fg:=fun i=>g(f i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more last).
 pose proof(last _ rd)as subject;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in subject.
 eapply(go L fg(rn g h)(rn g z)both subject).
 pose(rs1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ both rs).
 apply and_intro.
 - eapply(ArithmeticFusedOperandNeutralChildren.operand L(rename_parameters fg Q)(rename_parameters fg K)(rename_parameters fg M)
   (ArithmeticTypingOffsetParameters.rename_parameters fg F)(rn fg T0)(rn fg R0)(rn fg budget)(rn fg w)(ArithmeticParallelPassObservation.ren fg r)
   (rn fg j)(rn fg(s 1))(rn fg k)(rn fg E)(rn fg D)(rn fg u)(rn fg x)(rn fg U)(rn fg(s 3))(rn g h)(rn g z)(rn fg A)cd(rn fg A)(rn fg ca)(rn fg av)rs1).
   + lift both prev ArithmeticFusedOperandStamp.row_ren.
   + lift both loc ArithmeticFusedOperandScene.scene_ren.
   + exact(both _ fit).
   + lift both child ArithmeticFusedPathDeclarationApplicationSource.observed_ren.
   + exact subject.
   + exact dom.
   + lift both sort0 ArithmeticWorkerBodyLabelledLambda.sorted_rename.
 - exact(ArithmeticFusedPathDeclarationSortRanks.normal _ _ _ _ _ _ _ _ _ _ _ (ArithmeticFusedPathDeclarationProductRanks.compact rs1)
    (ArithmeticFusedPathDeclarationProductRanks.normal rs1)(ArithmeticFusedPathDeclarationProductRanks.ksize rs1)(ArithmeticFusedPathDeclarationProductRanks.paid rs1)subject).
Qed.
End ArithmeticDevelopedPhysicalOperandDomain.
Print Assumptions ArithmeticDevelopedPhysicalOperandDomain.in_checker.
Print Assumptions ArithmeticDevelopedPhysicalOperandDomain.from_product.
Print Assumptions ArithmeticDevelopedPhysicalOperandDomain.at_root.
Print Assumptions ArithmeticDevelopedPhysicalOperandDomain.at_application.
