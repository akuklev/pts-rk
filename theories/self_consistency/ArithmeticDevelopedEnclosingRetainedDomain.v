(** Meet the physical returned annotation and the substituted original
    classifier domain at the same literal endpoint in a single checker.
    Both classifier fields are read with the actual lifted substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTypedSourcePackets ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows
 ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticDevelopedEnclosingRetainedFields ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalSourceClock ArithmeticFusedSymbolicOffsetRoot
 ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyPolicy ArithmeticUniformSweepWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticSelectedStampWitness ArithmeticFusedCompactVariableOrigin ArithmeticFusedOccurrenceCopyHead ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticDevelopedRetainedCallerProduct ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedCertifiedShift ArithmeticFusedPathDeclarationProductRanks.
Module ArithmeticDevelopedEnclosingRetainedDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation ctx:=(binary GExtend).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Abbreviation shifted Q a b:=(fact(syntax_table Q)(Succ(syntax_bound Q))Shift[Zero;a;b]).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].

Definition fields N n k u W raw script L B U V up ar br ha hb:=
 And(Eq W(pi U V))(And(Eq raw(pi ar br))(And(shifted N u up)
 (And(Le(Succ ha)script)(And(Le(Succ hb)script)
 (And(row N n k u U ar ha L)(row N(Succ n)(Succ k)up V br hb B)))))).

Theorem at_classifier G K N n k u W raw script L B Z
 (mn:derives G(conditions N))(inside:derives G(inc K N))(product:derives G(prod W))
 (paid:derives G(row K n k u W raw script(pi L B)))
 (go:forall J f U V up ar br ha hb,ext G J f->derives J(fields(rm f N)(rn f n)(rn f k)(rn f u)(rn f W)(rn f raw)(rn f script)
   (rn f L)(rn f B)U V up ar br ha hb)->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(r:derives G(row N n k u W raw script(pi L B))).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.numeric G K N Substitute[k;u;W;raw]inside(and_left _ _ _ paid))|
   exact(ArithmeticTypedSourceTransfer.auxiliary G K N ArithmeticNormalizedProgram.ReadN[n;raw;script;pi L B]inside(and_right _ _ _ paid))]. }
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G W Z product);intros J f U V more shape.
 pose proof(more _ r)as pair;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in pair.
 eapply(ArithmeticCapturedBinderRows.project J(rm f N)false(rn f n)(rn f k)(rn f u)(rn f W)U V(rn f raw)(rn f script)(pi(rn f L)(rn f B))
  (rename_formula f Z)ltac:(lift more mn conditions_rename)shape pair).
 intros H g up ar br ha hb L1 B1 next rawshape endpoint cost shifted0 dom cod;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next);pose(fg:=fun i=>g(f i)).
 rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in endpoint.
 pose(leq:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ endpoint);pose(beq:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ endpoint).
 pose(bill:=ArithmeticCapturedBinderRows.scripts H false _ ha hb cost);rewrite rename_term_comp in bill.
 apply(go H fg(rn g U)(rn g V)up ar br ha hb both);unfold fields.
 apply and_intro;[pose proof(next _ shape)as s;cbn[rename_formula]in s;rewrite rename_term_comp,ArithmeticBinaryConstructors.binary_rename in s;exact s|].
 apply and_intro;[rewrite rename_term_comp in rawshape;exact rawshape|].
 apply and_intro;[rewrite ArithmeticCapturedBetaEndpoint.model_comp,rename_term_comp in shifted0;exact shifted0|].
 apply and_intro;[exact(and_left _ _ _ bill)|apply and_intro;[exact(and_right _ _ _ bill)|]].
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in dom,cod;repeat rewrite rename_term_comp in dom;repeat rewrite rename_term_comp in cod.
 apply and_intro;apply and_intro;[exact(and_left _ _ _ dom)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ dom)];eqs|
   exact(and_left _ _ _ cod)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ cod)];eqs].
Qed.

Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing. Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation bank:=ArithmeticDevelopedPhysicalSourceClock.budget. Local Abbreviation base:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation trn:=ArithmeticUniformSweepWitness.transition. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address.
Section Site.
Context {G X Z P w K a D I U V C oh th F T R budget v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (n:=s 1)(M:=dst F T R)
 (ev:event G X Z P w K M a D I U V C oh th F T R budget v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Context {fn x W o l init il g h rawW certW L B A t goal}
 (node:derives G(reg X Z P w(addr n a)(app fn x)l init il W g h))(trail:track G p(a 4)init il n(phys s)(tag s))
 (clock:bank G(base R0 Pol)p d v(obs X))(done:derives G(trn(base R0 Pol)p n(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (caller:derives G(orig X(Succ n)(a 1)fn x W o))(request:derives G(row K n(w 4)(w 5)W rawW certW(pi L B)))
 (head:derives G(Eq(r 9)(lam A t)))
 (go:forall J f N raw body script da db U0 V0 up ar br ha hb,ext G J f->derives J(conditions N)->
   derives J(row(rm f K)(rn f n)(rn f(w 4))(rn f(w 5))(app(rn f fn)(rn f x))raw script(lam(rn f L)body))->
   derives J(typed(rm f M)(Succ(rn f n))(ctx(rn f D)(rn f L))body(rn f B))->
   derives J(Le(Succ da)script)->derives J(Le(Succ db)script)->
   derives J(rd N(rn f n)(rn f A)da(rn f L))->derives J(rd N(Succ(rn f n))(rn f t)db body)->
   derives J(fields N(rn f n)(rn f(w 4))(rn f(w 5))(rn f W)(rn f rawW)(rn f certW)(rn f L)(rn f B)U0 V0 up ar br ha hb)->
   derives J(rename_formula f goal)).
Theorem at_registered (product:derives G(prod W)):derives G goal.
Proof.
 eapply(ArithmeticDevelopedEnclosingRetainedFields.at_registered G X Z P w K a D I U V C oh th F T R budget v ctrl p q d kind s r F0 Copy mark flag R0 Pol
  fn x W o l init il g h rawW certW L B A t goal ev node trail clock done caller request head).
 intros J f N raw script body da db more ok includes source normal ad ab actual child.
 pose proof(more _ request)as req;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in req.
 eapply(at_classifier J(rm f K)N(rn f n)(rn f(w 4))(rn f(w 5))(rn f W)(rn f rawW)(rn f certW)(rn f L)(rn f B)(rename_formula f goal)
 ok includes ltac:(lift more product ArithmeticFusedPathDeclarationRecoveredProduct.product_ren)req).
 intros H z U0 V0 up ar br ha hb next data;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next);pose(fz:=fun i=>z(f i)).
 repeat rewrite rename_term_comp in data.
 apply(go H fz(rm z N)(rn z raw)(rn z body)(rn z script)(rn z da)(rn z db)U0 V0 up ar br ha hb both ltac:(lift next ok conditions_rename)).
 - pose proof(next _ source)as sr;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticBinaryConstructors.binary_rename in sr;repeat rewrite rename_term_comp in sr;exact sr.
 - pose proof(next _ normal)as tc;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticBinaryConstructors.binary_rename in tc;
   cbn[rename_term]in tc;repeat rewrite rename_term_comp in tc;exact tc.
 - exact(next _ ad).
 - exact(next _ ab).
 - pose proof(next _ actual)as h0;rewrite ArithmeticTypedSourcePackets.read_rename in h0;repeat rewrite rename_term_comp in h0;exact h0.
 - pose proof(next _ child)as h0;rewrite ArithmeticTypedSourcePackets.read_rename in h0;cbn[rename_term]in h0;repeat rewrite rename_term_comp in h0;exact h0.
 - exact data.
Qed.
Theorem at_caller annotation original classifier label
 (signed:derives G(ArithmeticDevelopedRegisteredOperator.operator X Z n D(lam annotation original)classifier label))
 (nested:derives G(ArithmeticFusedOccurrenceCopyHead.shape true original))
 (shift:derives G(ArithmeticDevelopedCertifiedShift.witnessed(w 4)classifier(pi(o 0)(o 1)))):derives G goal.
Proof.
 pose(e:=ev);destruct e as [[auth ready root decl res paid place my]level money ih site es kids frm align cp post lhs rhs].
 apply at_registered;eapply(ArithmeticDevelopedRetainedCallerProduct.at_caller G X Z n D annotation original classifier label(w 4)(Succ n)(a 1)fn x W o).
 - exact(and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 - exact signed.
 - exact nested.
 - exact caller.
 - exact shift.
Qed.
End Site.
End ArithmeticDevelopedEnclosingRetainedDomain.
Print Assumptions ArithmeticDevelopedEnclosingRetainedDomain.at_classifier.
Print Assumptions ArithmeticDevelopedEnclosingRetainedDomain.at_registered.
Print Assumptions ArithmeticDevelopedEnclosingRetainedDomain.at_caller.
