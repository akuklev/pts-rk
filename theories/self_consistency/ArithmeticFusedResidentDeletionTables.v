(** Fixed tables for the certificate induction. Input scopes, the
    substitution of the closed filler and its weak reduction are all
    obtained from the original operations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFusedResidentScriptBounds ArithmeticTypedModelSyntax
 ArithmeticWorkerBodyAtomicSyntax ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionModelSyntax ArithmeticWeakSubstitutionConstruction
 ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackFunctionSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticFusedZeroSelection ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFusedSymbolicReadSubstitution ArithmeticStandardChainSyntax
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticSubstitutionScope ArithmeticScopeCarrier ArithmeticProjectedRawInput
 ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticStructuralCallBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTermTowerBounds ArithmeticCallSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticDomainSyntax.
Module ArithmeticFusedResidentDeletionTables.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation filler:=(unary TSort(nc 0)). Local Abbreviation op:=ArithmeticReadbackFunctionSyntax.op. Local Abbreviation query:=ArithmeticNormalizedProgram.query.
Local Abbreviation sub W R k t x:=(fact R(Succ W)Substitute[k;filler;t;x]). Local Abbreviation sc W R n t:=(fact R(Succ W)Scope[n;t]).
Local Abbreviation wf:=ArithmeticNormalizedProgram.WeakTarget. Local Abbreviation weak V T n t w a:=(ArithmeticNormalizedFacts.fact T(Succ V)wf[n;t;w;a]).
Local Abbreviation cap:=ArithmeticScopeCarrier.scope_limit. Local Abbreviation wo:=ArithmeticWeakSubstitutionModelSyntax.original_limit.
Local Abbreviation wa:=ArithmeticWeakSubstitutionSetup.auxiliary_limit. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation read:=ArithmeticFusedResidentScriptBounds.read. Local Abbreviation room:=ArithmeticFusedResidentScriptBounds.room.
Local Abbreviation mod W R:=(model W R(Succ W)). Local Abbreviation norm W R N:=(ArithmeticNormalizedFacts.model W R(Succ W)N(Succ W)).
Local Opaque it.
Definition seed P:=Add(normal_bound P)filler.
Definition base P:=sum[syntax_bound P;normal_bound P;seed P;it 153(seed P);invoke Scope[seed P;seed P];invoke Natural[Zero;Zero]].
Definition top W:=sum[W;cap W;wo W;wa W;query(op true)[W;W;W;W];query(op false)[W;W;W;W]].
Lemma base_ren P g:rn g(base P)=base(rename_parameters g P).
Proof. unfold base,sum;cbn[fold_right rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename,!ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma top_ren W g:rn g(top W)=top(rn g W).
Proof. unfold top,sum,query;cbn[fold_right rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticWeakSubstitutionModelSyntax.original_limit_rename,
 ArithmeticWeakSubstitutionSetup.auxiliary_limit_rename,!ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.

Record tables G P M W R N:=Tables {source:derives G(conditions P); target:derives G(conditions M); original:derives G(mod W R);
 normalized:derives G(norm W R N); lower:derives G(Le(base P)W); syntax:derives G(Le(top W)(syntax_bound M)); normal:derives G(Le(top W)(normal_bound M))}.
Arguments source {_ _ _ _ _ _} _. Arguments target {_ _ _ _ _ _} _. Arguments original {_ _ _ _ _ _} _. Arguments normalized {_ _ _ _ _ _} _.
Arguments lower {_ _ _ _ _ _} _. Arguments syntax {_ _ _ _ _ _} _. Arguments normal {_ _ _ _ _ _} _.
Lemma later G P M W R N J g (m:mv G J g)(a:tables G P M W R N):tables J(rename_parameters g P)(rename_parameters g M)(rn g W)(rn g R)(rn g N).
Proof. destruct a as [p q r n b s l];constructor;[lift m p conditions_rename|lift m q conditions_rename|lift m r model_rename|lift m n ArithmeticNormalizedFacts.model_rename| | |];
 first[rewrite <-base_ren;exact(m _ b)|rewrite <-top_ren;first[exact(m _ s)|exact(m _ l)]]. Qed.
Lemma choose G P Z (mp:derives G(conditions P))(go:forall J g M W R N,mv G J g->tables J(rename_parameters g P)M W R N->derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G(base P));intros J g R N H S0 m cfg.
 pose(W:=rn g(base P)). eapply(ArithmeticSourceModelWitnesses.with_model J(top W));intros L f T U V A more _ _ _ _ out.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(h:=fun i=>f(g i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(more _ cfg)as cm;rewrite ArithmeticStandardChainSyntax.common_rename in cm.
 apply(go L h(ArithmeticTypedModelSyntax.instance(rn f(top W))T U V A)(rn f W)(rn f R)(rn f N)both).
 constructor;[lift both mp conditions_rename|exact out|exact(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ cm)|exact(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ cm)| | |].
 - unfold W;rewrite rename_term_comp,base_ren;apply reflexive.
 - rewrite <-top_ren;apply ArithmeticTypedModelSyntax.syntax_cover.
 - rewrite <-top_ren;apply ArithmeticTypedModelSyntax.normal_cover.
Qed.
Section Operations.
Context {G P M W R N} (tab:tables G P M W R N).
Local Ltac picked a:=eapply transitive;[|exact(lower a)];unfold base;ArithmeticFusedZeroSelection.pick.
Local Ltac target_bound ax:=eapply transitive;[|exact ax];unfold top;ArithmeticFusedZeroSelection.pick.
Lemma src_syn:derives G(Le(syntax_bound P)W). Proof. picked tab. Qed.
Lemma src_norm:derives G(Le(normal_bound P)W). Proof. picked tab. Qed.
Lemma target_syn:derives G(Le W(syntax_bound M)). Proof. target_bound (syntax tab). Qed.
Lemma seed_bound:derives G(Le(normal_bound P)(seed P)). Proof. apply ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.extend_right. Qed.
Lemma filler_bound:derives G(Le filler(seed P)). Proof. apply ArithmeticDigitBounds.ArithmeticDigitBounds.extend_left. Qed.
Lemma scope_price n t (nn:derives G(Le n(seed P)))(tt0:derives G(Le t(seed P))):derives G(Le(invoke Scope[n;t])W).
Proof. eapply transitive with(t:=invoke Scope[seed P;seed P]);[repeat first[apply reflexive|exact nn|exact tt0|apply ArithmeticStructuralCallBounds.pair_monotone]|picked tab]. Qed.
Lemma closed_scope n (nn:derives G(Le n(seed P))):derives G(sc W R n filler).
Proof. eapply(ArithmeticScopeConstructors.leaf G false _ _ n(nc 0)Zero);[exact(original tab)|eapply ArithmeticNumericConstructors.zero;[exact(original tab)|picked tab]|apply eq_reflexivity|apply scope_price;[exact nn|apply filler_bound]]. Qed.
Lemma field b n t d H j (rd:derives G(read b P n t d H)):derives G(Le(nth j[n;t;d;H]Zero)(normal_bound P)).
Proof. exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot(op b))[n;t;d;H]j rd)). Qed.
Local Abbreviation endpoint:=ArithmeticReadbackScopeSyntax.endpoint.
Lemma endpoint_bound b out n t d H (rd:derives G(read b P n t d H)):derives G(Le(endpoint out t H)(seed P)).
Proof. eapply transitive;[|exact seed_bound];destruct out;[exact(field _ _ _ _ _ 3 rd)|exact(field _ _ _ _ _ 1 rd)]. Qed.
Lemma endpoint_scope b out n t d H (rd:derives G(read b P n t d H)):derives G(sc W R n(endpoint out t H)).
Proof. eapply(ArithmeticReadbackScopes.endpoint_scope G(ArithmeticReadbackScopeSyntax.read_kind b)out _ _ W _ _ R n t d H src_syn(original_model _ _ (source tab))(original tab)(normal_model _ _ (source tab))).
 - rewrite ArithmeticReadbackScopeSyntax.read_operation;exact rd.
 - exact(scope_price _ _ (transitive _ _ _ _ (field _ _ _ _ _ 0 rd)seed_bound)(endpoint_bound _ _ _ _ _ _ rd)).
Qed.
Lemma target_scope b n k t d H x (fit:derives G(Le k n))(rd:derives G(read b P(Succ n)t d H))(sx:derives G(sub W R k t x)):
 derives G(sc(syntax_bound M)(syntax_table M)n x).
Proof.
 pose(nb:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (field _ _ _ _ _ 0 rd)seed_bound)).
 eapply(ArithmeticSubstitutionScope.scope_substitute G W(syntax_bound M)R(syntax_table M)n k filler t x ltac:(target_bound (syntax tab))
 (original tab)(original_model _ _ (target tab))fit(endpoint_scope _ false _ _ _ _ rd)).
 - eapply ArithmeticModelCarrier.original_fact;[exact target_syn|exact(original tab)|exact(original_model _ _ (target tab))|apply closed_scope;exact nb].
 - exact sx.
Qed.
Lemma allowed b n t d H k x y (rd:derives G(read b P(Succ n)t d H))(sx:derives G(sub W R k t x))(sy:derives G(sub W R k H y)):
 derives G(room b M n x d y).
Proof.
 pose(nb:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (field _ _ _ _ _ 0 rd)src_norm)).
 pose(db:=transitive _ _ _ _ (field _ _ _ _ _ 2 rd)src_norm).
 pose(xb:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G R(Succ W)Substitute[k;filler;t;x]3 sx)).
 pose(yb:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G R(Succ W)Substitute[k;filler;H;y]3 sy)).
 eapply transitive with(t:=query(op b)[W;W;W;W]);[repeat first[apply reflexive|exact nb|exact db|exact xb|exact yb|apply ArithmeticStructuralCallBounds.pair_monotone]|destruct b;target_bound (normal tab)].
Qed.
Lemma compute_endpoint b out n k t d H Z (fit:derives G(Le k n))(rd:derives G(read b P(Succ n)t d H))
 (go:forall J g x,mv G J g->derives J(sub(rn g W)(rn g R)(rn g k)(rn g(endpoint out t H))x)->derives J(rename_formula g Z)):derives G Z.
Proof.
 pose(nb:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (field _ _ _ _ _ 0 rd)seed_bound)).
 eapply(ArithmeticProjectedRawInput.observe G(seed P)n k filler (endpoint out t H) Z);[exists W,R;split;[exact(original tab)|apply closed_scope;exact nb]|
 exists W,R;split;[exact(original tab)|exact(endpoint_scope _ out _ _ _ _ rd)]|exact fit|exact nb|exact filler_bound|exact(endpoint_bound _ out _ _ _ _ rd)|].
 intros J g x m value;apply(go J g x m).
 pose(lim:=ltac:(picked tab):derives G(Le(it 153(seed P))W)).
 pose proof(m _ lim)as size;cbn[rename_formula]in size;rewrite ArithmeticTermTowerBounds.iterate_rename in size.
 eapply ArithmeticModelCarrier.original_fact;[exact size|exact(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ value)|lift m (original tab) model_rename|exact(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ value)].
Qed.
Definition compute b:=compute_endpoint b false.
Lemma weak_at n k t d u x y (fit:derives G(Le k n))(rd:derives G(weak(normal_bound P)(normal_table P)(Succ n)t d u))
 (sx:derives G(sub W R k t x))(sy:derives G(sub W R k u y)):derives G(weak(normal_bound M)(normal_table M)n x d y).
Proof.
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G(normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot wf)[Succ n;t;d;u]0 rd))seed_bound)).
 pose(r:=ArithmeticRelativeModelCarrier.two_model_fact G _ W _ W _ R _ N wf[Succ n;t;d;u] src_norm src_syn(original_model _ _ (source tab))(original tab)(normal_model _ _ (source tab))(normalized tab)rd).
 pose(pkg:=ArithmeticWeakSubstitutionConstruction.construct G W R N n k filler t d u x y(original tab)(normalized tab)fit(closed_scope n nn)r sx sy).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact pkg];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticNormalizedFacts.fact_rename.
 match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(ArithmeticWeakSubstitutionModelSyntax.storage W) F);pose(pt:=here C F)end.
 pose proof(m _ (target tab))as q;rewrite conditions_rename in q.
 pose(bb:=ltac:(target_bound (syntax tab)):derives G(Le(wo W)(syntax_bound M))). pose(aa:=ltac:(target_bound (normal tab)):derives G(Le(wa W)(normal_bound M))).
 pose proof(m _ bb)as s;pose proof(m _ aa)as a;cbn[rename_formula]in s,a;rewrite ArithmeticWeakSubstitutionModelSyntax.original_limit_rename in s;rewrite ArithmeticWeakSubstitutionSetup.auxiliary_limit_rename in a.
 eapply ArithmeticRelativeModelCarrier.two_model_fact;[exact a|exact s|exact(and_left _ _ _ pt)|exact(original_model _ _ q)|exact(and_left _ _ _ (and_right _ _ _ pt))|exact(normal_model _ _ q)|exact(and_right _ _ _ (and_right _ _ _ pt))].
Qed.
End Operations.
End ArithmeticFusedResidentDeletionTables.
Print Assumptions ArithmeticFusedResidentDeletionTables.choose.
Print Assumptions ArithmeticFusedResidentDeletionTables.weak_at.
