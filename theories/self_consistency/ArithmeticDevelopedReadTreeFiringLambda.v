(** A physical firing that returns a lambda identifies the normal body of
    the registered application at the dependent codomain of its classifier. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticBinaryConstructors ArithmeticSelectedStampWitness ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticCapturedBetaEndpoint ArithmeticTypedSourcePackets ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedLambdaFlow ArithmeticParallelPassObservation ArithmeticDevelopedPhysicalOperand
 ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalSourceClock
 ArithmeticUniformSweepSite ArithmeticUniformSweepWitness ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedReadTreeFiringTyping ArithmeticOriginalApplicationOccurrences ArithmeticFusedCompactVariableOrigin
 ArithmeticFusedZeroHead ArithmeticTypedLambdaBody ArithmeticDomainSyntax.
Module ArithmeticDevelopedReadTreeFiringLambda.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp). Local Abbreviation ctx:=(binary GExtend).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation edge:=ArithmeticParallelPassObservation.obs.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

Lemma read_lambda G K n t script y (mk:derives G(conditions K))(input:derives G(shape t))(cert:derives G(rd K n t script y)):
 derives G(shape y).
Proof.
 eapply(ArithmeticDevelopedLambdaFlow.open_head G t _ input);intros J f a b more head.
 pose proof(more _ cert)as r;rewrite ArithmeticTypedSourcePackets.read_rename in r.
 assert(lit:derives J(rd(rm f K)(rn f n)(lam a b)(rn f script)(rn f y)))by(eapply ArithmeticFactTransport.transport;[|exact r];eqs).
 rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 eapply(ArithmeticCapturedBinderRead.observe J(rm f K)true(rn f n)a b(rn f script)(rn f y)_ ltac:(lift more mk conditions_rename)lit).
 intros I g da db A B next out _ _ _;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 exact(ArithmeticFusedOccurrenceCopyHead.shape_at I true _ A B out).
Qed.

Lemma after_step G K q n raw first script y (mk:derives G(conditions K))(mq:derives G(frame q))
 (physical:derives G(edge q n raw first))(head:derives G(shape first))(cert:derives G(rd K n raw script y)):derives G(shape y).
Proof.
 eapply or_elim;[exact physical| |].
 - match goal with |-derives (?H::?J) _=>pose(eq0:=and_right _ _ _ (here J H))end.
   eapply(read_lambda _ K n first script y);[apply under;exact mk|apply under;exact head|].
   eapply ArithmeticFactTransport.transport;[|apply under;exact cert];eqs.
 - eapply(ArithmeticDevelopedPhysicalOperand.forward_pass _ K q n raw first script y _);[apply under;exact mk|apply under;exact mq|apply here|apply under;exact cert|].
   intros J f Q c more ok _ _ r;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
   pose proof(more _ (under _ _ _ head))as h;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in h.
   exact(read_lambda J Q(rn f n)(rn f first)c(rn f y)ok h r).
Qed.

Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation bank:=ArithmeticDevelopedPhysicalSourceClock.budget. Local Abbreviation base:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation trn:=ArithmeticUniformSweepWitness.transition. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address.

Theorem at_product G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol
 fn x W o l init il g h rawW certW L B goal (n:=s 1)(M:=dst F T R)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol)
 (node:derives G(reg X Z P w(addr n a)(app fn x)l init il W g h))(trail:track G p(a 4)init il n(phys s)(tag s))
 (clock:bank G(base R0 Pol)p d v(obs X))(done:derives G(trn(base R0 Pol)p n(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(request:derives G(row K n(w 4)(w 5)W rawW certW(pi L B)))
 (fired:derives G(shape(r 9)))
 (go:forall J f raw script body,ext G J f->
   derives J(row(rm f K)(rn f n)(rn f(w 4))(rn f(w 5))(rn f(app fn x))raw script(lam(rn f L)body))->
   derives J(rd(rm f K)(rn f n)(rn f(phys s))script(lam(rn f L)body))->
   derives J(typed(rm f M)(Succ(rn f n))(ctx(rn f D)(rn f L))body(rn f B))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticDevelopedReadTreeFiringTyping.at_application (F:=F)(T:=T)(R:=R)ev fn x W o l init il g h rawW certW(pi L B)goal node trail clock done caller request).
 intros J f raw script y more source cert classified.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev more).
 destruct ev1 as [[auth ready root decl res paid place my]level money ih site es kids frm align cp post lhs rhs].
 pose(hd:=after_step J(rm f K)(ArithmeticParallelPassObservation.ren f q)(rn f n)(rn f(phys s))(rn f(r 9))script y
  (ArithmeticFusedPathDeclarationProductRanks.compact res)(and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 site)))
  ltac:(unfold phys;rewrite ArithmeticBinaryConstructors.binary_rename;exact(ArithmeticUniformSweepSite.real site))
  ltac:(lift more fired ArithmeticFusedOccurrenceCopyHead.shape_ren)cert).
 eapply(ArithmeticDevelopedLambdaFlow.open_head J y _ hd);intros H z A t next actual.
 pose(fz:=fun i=>z(f i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next).
 pose proof(next _ classified)as tc;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,
   ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp,ArithmeticBinaryConstructors.binary_rename in tc.
 assert(literal:derives H(typed(rm fz M)(rn fz n)(rn fz D)(lam A t)(pi(rn fz L)(rn fz B)))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ tc)| |exact(and_right _ _ _ tc)];eqs. }
 pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 pose proof(next _ mm)as cfg;rewrite conditions_rename in cfg.
 change(derives H(conditions(rm z(rm f M))))in cfg;rewrite ArithmeticCapturedBetaEndpoint.model_comp in cfg.
 pose(ch:=ArithmeticFusedZeroHead.children H(rm fz M)ArithmeticBinaryConstructors.LamNode(rn fz n)A t cfg(and_right _ _ _ literal)).
 pose(body:=ArithmeticTypedLambdaBody.body H _ _ _ _ (rn fz n)(rn fz D)A t(rn fz L)(rn fz B)(normal_model _ _ cfg)(and_left _ _ _ ch)(and_left _ _ _ literal)).
 pose(value:=transitivity _ _ _ _ actual(ArithmeticBinaryConstructors.binary_equal H TLam A t(rn fz L)t(and_left _ _ _ body)(eq_reflexivity _ _))).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go H fz(rn z raw)(rn z script)t both).
 - pose proof(next _ source)as sr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in sr.
   apply and_intro;[exact(and_left _ _ _ sr)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ sr)];eqs].
 - pose proof(next _ cert)as cr;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in cr.
   eapply ArithmeticFactTransport.transport;[|exact cr];eqs.
 - exact(and_intro _ _ _ (and_right _ _ _ body)(and_right _ _ _ ch)).
Qed.
End ArithmeticDevelopedReadTreeFiringLambda.
Print Assumptions ArithmeticDevelopedReadTreeFiringLambda.at_product.
