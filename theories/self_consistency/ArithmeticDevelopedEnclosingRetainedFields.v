(** Read the two fields of the physical lambda immediately after a recorded
    firing. Each field uses a strict predecessor of the actual subject
    certificate. The endpoint annotation is the requested product domain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTypedSourcePackets ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticTypedSourceTransfer ArithmeticDevelopedReadbackSupply ArithmeticDevelopedPhysicalOperand ArithmeticParallelPassObservation
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticDomainSyntax
 ArithmeticCapturedBetaEndpoint ArithmeticDevelopedReadTreeFiringLambda ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalSourceClock ArithmeticFusedSymbolicOffsetRoot ArithmeticUniformSweepBetaSource
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticUniformSweepWitness ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness
 ArithmeticFusedCompactVariableOrigin ArithmeticUniformSweepSite ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOccurrenceCopyHead.
Module ArithmeticDevelopedEnclosingRetainedFields.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation ctx:=(binary GExtend). Local Abbreviation edge:=ArithmeticParallelPassObservation.obs. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].

Local Lemma residual G K q n raw first script y Z (mk:derives G(conditions K))(mq:derives G(frame q))
 (physical:derives G(edge q n raw first))(cert:derives G(rd K n raw script y))
 (go:ArithmeticDevelopedReadbackSupply.final G K true n y script first Z):derives G Z.
Proof.
 eapply or_elim;[exact physical| |].
 - match goal with |- derives (?P::?J) _ => pose(H:=P::J);pose(same:=and_right _ _ _ (here J P)) end.
   assert(m:ext G H(fun i=>i))by(intros X h;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact h).
   pose proof(go H(fun i=>i)K script m)as use.
   assert(pm:rm(fun i=>i)K=K)by(unfold rm;transitivity(map_parameters(fun x=>x)K);
     [apply map_parameters_ext,ArithmeticClauseRenaming.term_identity|apply map_parameters_identity]).
   rewrite pm,!ArithmeticClauseRenaming.term_identity,ArithmeticInductionSyntax.rename_identity in use.
   apply use;[apply under;exact mk| |apply reflexive|].
   + apply and_intro;[apply under;exact(ArithmeticTypedSourceTransfer.joint _ _ mk)|apply and_intro;[apply under;exact(ArithmeticTypedSourceTransfer.joint _ _ mk)|apply and_intro;apply reflexive]].
   + eapply ArithmeticFactTransport.transport;[|apply under;exact cert];eqs.
 - eapply(ArithmeticDevelopedPhysicalOperand.forward_pass _ K q n raw first script y Z);[apply under;exact mk|apply under;exact mq|apply here|apply under;exact cert|].
   intros J f N e more ok included fee r;apply(go J f N e (fun U h=>more U(under _ _ _ h))ok included fee r).
Qed.

Theorem at_step G K q n raw first script y A t L b Z (mk:derives G(conditions K))(mq:derives G(frame q))
 (physical:derives G(edge q n raw first))(cert:derives G(rd K n raw script y))
 (start:derives G(Eq first(lam A t)))(end0:derives G(Eq y(lam L b)))
 (go:forall J f N da db,ext G J f->derives J(conditions N)->derives J(inc(rm f K)N)->
  derives J(Le(Succ da)(rn f script))->derives J(Le(Succ db)(rn f script))->
  derives J(rd N(rn f n)(rn f A)da(rn f L))->derives J(rd N(Succ(rn f n))(rn f t)db(rn f b))->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(residual G K q n raw first script y Z mk mq physical cert).
 intros J f N e more ok includes fee read0.
 pose proof(more _ start)as first0;cbn[rename_formula]in first0;rewrite ArithmeticBinaryConstructors.binary_rename in first0.
 assert(input:derives J(rd N(rn f n)(lam(rn f A)(rn f t))e(rn f y)))by(eapply ArithmeticFactTransport.transport;[|exact read0];eqs).
 eapply(ArithmeticCapturedBinderRead.observe J N true(rn f n)(rn f A)(rn f t)e(rn f y)(rename_formula f Z)ok input).
 intros H g da db A1 b1 next out trace left right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next);pose(fg:=fun i=>g(f i)).
 pose proof(both _ end0)as done0;cbn[rename_formula]in done0;rewrite ArithmeticBinaryConstructors.binary_rename in done0.
 rewrite rename_term_comp in out.
 pose(parts:=transitivity _ _ _ _ (symmetry _ _ _ out)done0).
 pose(ann:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ parts);pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ parts).
 pose proof(next _ fee)as bill;cbn[rename_formula]in bill;rewrite rename_term_comp in bill.
 apply(go H fg(rm g N)da db both).
 - lift next ok conditions_rename.
 - pose proof(next _ includes)as inc0;rewrite ArithmeticTypedSourceTransfer.includes_rename,ArithmeticCapturedBetaEndpoint.model_comp in inc0;exact inc0.
 - eapply transitive;[|exact bill];eapply right_equality;[exact(symmetry _ _ _ trace)|apply ArithmeticBinaryConstructors.first_bound].
 - eapply transitive;[|exact bill];eapply right_equality;[exact(symmetry _ _ _ trace)|apply ArithmeticBinaryConstructors.second_bound].
 - rewrite !rename_term_comp in left;eapply ArithmeticFactTransport.transport;[|exact left];eqs.
 - rewrite !rename_term_comp in right;eapply ArithmeticFactTransport.transport;[|exact right];eqs.
Qed.

Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation bank:=ArithmeticDevelopedPhysicalSourceClock.budget. Local Abbreviation base:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation trn:=ArithmeticUniformSweepWitness.transition. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address.

Theorem at_registered G X Z P w K a D I U V C oh th F T R budget v ctrl p q d kind s r F0 Copy mark flag R0 Pol
 fn x W o l init il g h rawW certW L B A t goal (n:=s 1)(M:=dst F T R)
 (ev:event G X Z P w K M a D I U V C oh th F T R budget v ctrl p q d kind s r F0 Copy mark flag R0 Pol)
 (node:derives G(reg X Z P w(addr n a)(app fn x)l init il W g h))(trail:track G p(a 4)init il n(phys s)(tag s))
 (clock:bank G(base R0 Pol)p d v(obs X))(done:derives G(trn(base R0 Pol)p n(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(request:derives G(row K n(w 4)(w 5)W rawW certW(pi L B)))
 (retained:derives G(Eq(r 9)(lam A t)))
 (go:forall J f N raw script body da db,ext G J f->derives J(conditions N)->derives J(inc(rm f K)N)->
  derives J(row(rm f K)(rn f n)(rn f(w 4))(rn f(w 5))(app(rn f fn)(rn f x))raw script(lam(rn f L)body))->
  derives J(typed(rm f M)(Succ(rn f n))(ctx(rn f D)(rn f L))body(rn f B))->
  derives J(Le(Succ da)script)->derives J(Le(Succ db)script)->
  derives J(rd N(rn f n)(rn f A)da(rn f L))->derives J(rd N(Succ(rn f n))(rn f t)db body)->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticDevelopedReadTreeFiringLambda.at_product G X Z P w K a D I U V C oh th F T R budget v ctrl p q d kind s r F0 Copy mark flag R0 Pol
  fn x W o l init il g h rawW certW L B goal ev node trail clock done caller request(ArithmeticFusedOccurrenceCopyHead.shape_at _ true _ _ _ retained)).
 intros J f raw script body more source cert normal.
 pose(ev1:=ArithmeticDevelopedPhysicalCopyRules.later ev more).
 destruct ev1 as [[auth ready root decl res paid place my]level money ih site es kids frm align cp post lhs rhs].
 pose proof(more _ retained)as keep;cbn[rename_formula]in keep;rewrite ArithmeticBinaryConstructors.binary_rename in keep.
 eapply(at_step J(rm f K)(ArithmeticParallelPassObservation.ren f q)(rn f n)(rn f(phys s))(rn f(r 9))script(lam(rn f L)body)
 (rn f A)(rn f t)(rn f L)body(rename_formula f goal)(ArithmeticFusedPathDeclarationProductRanks.compact res)
 (and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 site)))
 ltac:(unfold phys;rewrite ArithmeticBinaryConstructors.binary_rename;exact(ArithmeticUniformSweepSite.real site))cert keep(eq_reflexivity _ _)).
 intros H z N da db next ok included ba bb left right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next);pose(fz:=fun i=>z(f i)).
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in included.
 apply(go H fz N(rn z raw)(rn z script)(rn z body)da db both ok included).
 - pose proof(next _ source)as sr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticBinaryConstructors.binary_rename in sr;
   repeat rewrite rename_term_comp in sr;exact sr.
 - pose proof(next _ normal)as tc;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticBinaryConstructors.binary_rename in tc;
   cbn[rename_term]in tc;repeat rewrite rename_term_comp in tc;exact tc.
 - exact ba.
 - exact bb.
 - repeat rewrite rename_term_comp in left;exact left.
 - repeat rewrite rename_term_comp in right;exact right.
Qed.
End ArithmeticDevelopedEnclosingRetainedFields.
Print Assumptions ArithmeticDevelopedEnclosingRetainedFields.at_step.
Print Assumptions ArithmeticDevelopedEnclosingRetainedFields.at_registered.
