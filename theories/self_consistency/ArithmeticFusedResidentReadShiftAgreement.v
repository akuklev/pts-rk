(** Identify the shifted endpoint of any independently obtained parent
    read with the physical read under the product binder. Each read and
    each insertion may have been produced in a different checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFusedResidentLiftedRead ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax
 ArithmeticUniformReadbackShift ArithmeticReadbackRecoveryBounds ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticNormalizedProgram
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticPolynomialShiftSyntax ArithmeticCallSyntax ArithmeticDomainSyntax ArithmeticFactTransport.
Module ArithmeticFusedResidentReadShiftAgreement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation op W R k a b:=(fact R(Succ W)Shift[k;a;b]).
Local Abbreviation raw W R:=(model W R(Succ W)). Local Abbreviation dst:=ArithmeticReadbackRecoveryBounds.destination.
Local Abbreviation aux:=ArithmeticReadbackRecoveryBounds.normal. Local Abbreviation cap:=ArithmeticPolynomialShiftSyntax.capacity.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma copy G P K n a h b (mp:derives G(conditions P))(mk:derives G(conditions K))
 (sb:derives G(Le(syntax_bound P)(syntax_bound K)))(nb:derives G(Le(normal_bound P)(normal_bound K)))(r:derives G(read P n a h b)):derives G(read K n a h b).
Proof. exact(ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.ReadN[n;a;h;b] nb sb
 (original_model _ _ mp)(original_model _ _ mk)(normal_model _ _ mp)(normal_model _ _ mk)r). Qed.

Theorem compare G P Q W R B T n k old raised e new back d H (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (mr:derives G(raw W R))(mt:derives G(raw B T))(fit:derives G(Le k n))(first:derives G(op W R k old raised))(last:derives G(op B T k new back))
 (parent:derives G(read Q n old e new))(physical:derives G(read P(Succ n)raised d H)):derives G(Eq back H).
Proof.
 pose(X:=sum[Succ n;raised;back]). pose(w:=sum[W;B;syntax_bound P;normal_bound P;syntax_bound Q;normal_bound Q;dst X e;aux X e]).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J g Ro N Y A m _ _ _ _ cfg.
 pose(K:=ArithmeticTypedModelSyntax.instance(rn g w)Ro N Y A). pose(s:=ArithmeticTypedModelSyntax.syntax_cover J(rn g w)). pose(l:=ArithmeticTypedModelSyntax.normal_cover J(rn g w)).
 pose(kr:=original_model J K cfg). pose(kn:=normal_model J K cfg).
 assert(par:derives J(read K(rn g n)(rn g old)(rn g e)(rn g new))).
 {eapply(copy J(rename_parameters g Q)K _ _ _ _ ltac:(lift m mq conditions_rename)cfg);
 [eapply transitive;[apply(m(Le(syntax_bound Q)w));unfold w;ArithmeticFusedZeroSelection.pick|exact s]|
 eapply transitive;[apply(m(Le(normal_bound Q)w));unfold w;ArithmeticFusedZeroSelection.pick|exact l]|lift m parent ArithmeticTypedSourcePackets.read_rename]. }
 assert(phy:derives J(read K(Succ(rn g n))(rn g raised)(rn g d)(rn g H))).
 {eapply(copy J(rename_parameters g P)K _ _ _ _ ltac:(lift m mp conditions_rename)cfg);
 [eapply transitive;[apply(m(Le(syntax_bound P)w));unfold w;ArithmeticFusedZeroSelection.pick|exact s]|
 eapply transitive;[apply(m(Le(normal_bound P)w));unfold w;ArithmeticFusedZeroSelection.pick|exact l]|lift m physical ArithmeticTypedSourcePackets.read_rename]. }
 assert(bs:derives J(Le(dst(rn g X)(rn g e))(syntax_bound K)))by(rewrite <-ArithmeticReadbackRecoveryBounds.destination_rename;eapply transitive;[apply(m(Le(dst X e)w));unfold w;ArithmeticFusedZeroSelection.pick|exact s]).
 assert(bn:derives J(Le(aux(rn g X)(rn g e))(normal_bound K)))by(rewrite <-ArithmeticReadbackRecoveryBounds.normal_rename;eapply transitive;[apply(m(Le(aux X e)w));unfold w;ArithmeticFusedZeroSelection.pick|exact l]).
 eapply(ArithmeticTypedSourcePackets.unique J K(Succ(rn g n))(rn g raised)(rn g e)(rn g d)(rn g back)(rn g H)cfg);[|exact phy].
 eapply(ArithmeticUniformReadbackShift.transport J _ _ _ _ (rn g X)(rn g e)_ _ _ _ true(rn g n)(rn g k)(rn g old)(rn g e)(rn g new)(rn g raised)(rn g back)kr kn kr kn bs bn par).
 - eapply(ArithmeticModelCarrier.original_fact J(rn g W)(syntax_bound K)(rn g R)Ro Shift _);[eapply transitive;[apply(m(Le W w));unfold w;ArithmeticFusedZeroSelection.pick|exact s]|lift m mr model_rename|exact kr|lift m first fact_rename].
 - eapply(ArithmeticModelCarrier.original_fact J(rn g B)(syntax_bound K)(rn g T)Ro Shift _);[eapply transitive;[apply(m(Le B w));unfold w;ArithmeticFusedZeroSelection.pick|exact s]|lift m mt model_rename|exact kr|lift m last fact_rename].
 - exact(m _ fit).
 - apply(m(Le(Succ n)X));unfold X;ArithmeticFusedZeroSelection.pick.
 - apply(m(Le raised X));unfold X;ArithmeticFusedZeroSelection.pick.
 - apply reflexive.
 - apply(m(Le back X));unfold X;ArithmeticFusedZeroSelection.pick.
Qed.

Theorem observe G P Q W R n k old raised e new d H Z (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (mr:derives G(raw W R))(fit:derives G(Le k n))(first:derives G(op W R k old raised))(par:derives G(read Q n old e new))(phy:derives G(read P(Succ n)raised d H))
 (go:forall J g B T,mv G J g->derives J(raw B T)->derives J(op B T(rn g k)(rn g new)(rn g H))->derives J(rename_formula g Z)):derives G Z.
Proof.
 pose(w:=sum[syntax_bound Q;cap n new;invoke Scope[n;new]]).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J g Ro N T A m _ _ _ _ cfg.
 pose(K:=ArithmeticTypedModelSyntax.instance(rn g w)Ro N T A). pose(q:=ltac:(lift m mq conditions_rename):derives J(conditions(rename_parameters g Q))).
 pose(kr:=original_model J K cfg). pose(s:=ArithmeticTypedModelSyntax.syntax_cover J(rn g w)).
 pose(r:=ltac:(lift m par ArithmeticTypedSourcePackets.read_rename):derives J(read(rename_parameters g Q)(rn g n)(rn g old)(rn g e)(rn g new))).
 assert(hs:derives J(fact Ro(Succ(syntax_bound K))Scope[rn g n;rn g new])).
 {eapply(ArithmeticReadbackScopes.endpoint_scope J ArithmeticReadbackScopeSyntax.NormalRead true _ _ _ _ _ _ (rn g n)(rn g old)(rn g e)(rn g new));
 [eapply transitive;[apply(m(Le(syntax_bound Q)w));unfold w;ArithmeticFusedZeroSelection.pick|exact s]|exact(original_model _ _ q)|exact kr|exact(normal_model _ _ q)|exact r|].
 eapply transitive;[|exact s];pose proof(m(Le(invoke Scope[n;new])w)ltac:(unfold w;ArithmeticFusedZeroSelection.pick))as z;cbn[rename_formula]in z;rewrite ArithmeticCallSyntax.invoke_rename in z;exact z. }
 assert(room:derives J(Le(cap(rn g n)(rn g new))(syntax_bound K)))by(rewrite <-ArithmeticPolynomialShiftSyntax.capacity_rename;eapply transitive;[apply(m(Le(cap n new)w));unfold w;ArithmeticFusedZeroSelection.pick|exact s]).
 eapply(ArithmeticFusedResidentLiftedRead.shift_at J K(rn g n)(rn g k)(rn g new)(rename_formula g Z)cfg room(m _ fit)hs).
 intros L f back more sh;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(h:=fun i=>f(g i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose(raw0:=ltac:(lift more kr model_rename):derives L(raw(rn f(syntax_bound K))(rn f Ro))).
 assert(ix:derives L(op(rn f(syntax_bound K))(rn f Ro)(rn h k)(rn h new)back)).
 {change(derives L(op(rn f(syntax_bound K))(rn f Ro)(rn f(rn g k))(rn f(rn g new))back)) in sh;rewrite !rename_term_comp in sh;exact sh. }
 pose(eq0:=compare L(rename_parameters h P)(rename_parameters h Q)(rn h W)(rn h R)(rn f(syntax_bound K))(rn f Ro)(rn h n)(rn h k)(rn h old)(rn h raised)(rn h e)(rn h new)back(rn h d)(rn h H)
 ltac:(lift both mp conditions_rename)ltac:(lift both mq conditions_rename)ltac:(lift both mr model_rename)raw0(both _ fit)ltac:(lift both first fact_rename)ix
 ltac:(lift both par ArithmeticTypedSourcePackets.read_rename)ltac:(lift both phy ArithmeticTypedSourcePackets.read_rename)).
 apply(go L h(rn f(syntax_bound K))(rn f Ro)both raw0).
 eapply ArithmeticFactTransport.transport;[|exact ix];eqs.
Qed.
End ArithmeticFusedResidentReadShiftAgreement.
Print Assumptions ArithmeticFusedResidentReadShiftAgreement.compare.
Print Assumptions ArithmeticFusedResidentReadShiftAgreement.observe.
