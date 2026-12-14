(** A physical read under an unused binder gives a counted reduction of
    the original operand to a normal endpoint. The closed sort used to
    remove the binder has an internally constructed atomic-normal row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticFusedSymbolicReadPath ArithmeticFusedResidentLoweredPath ArithmeticFusedCalleeReadNormal ArithmeticAtomicContractumObserver
 ArithmeticWorkerBodyAtomicSyntax ArithmeticProjectedRawInput ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticTermTowerBounds
 ArithmeticNumericConstructors ArithmeticScopeConstructors ArithmeticNormalConstructors ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticGuardedSubstitutionSweep ArithmeticDomainSyntax ArithmeticCallSyntax.
Module ArithmeticFusedResidentLoweredNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation seen:=ArithmeticWorkerBodyAtomicSyntax.seen. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation filler:=(unary TSort (nc 0)). Local Abbreviation atom:=ArithmeticNormalizedProgram.AtomicNormal.
Local Abbreviation query:=ArithmeticNormalizedProgram.query. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation path:=ArithmeticFusedSymbolicReadPath.path. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Opaque it.

Definition path_later G n U t H d old new J g (m:mv G J g)(p:path G n U t H d old new):
 path J(rn g n)(rn g U)(rn g t)(rn g H)(rn g d)(rn g old)(rn g new).
Proof.
 destruct p as [W R mr src dest A B C D Ro N F T cfg i cost red].
 exact(ArithmeticFusedSymbolicReadPath.Path _ _ _ _ _ _ _ _ (rn g W)(rn g R)ltac:(lift m mr model_rename)
 ltac:(lift m src ArithmeticGuardedSubstitutionSweep.raw_ren)ltac:(lift m dest ArithmeticGuardedSubstitutionSweep.raw_ren)
 (rn g A)(rn g B)(rn g C)(rn g D)(rn g Ro)(rn g N)(rn g F)(rn g T)ltac:(lift m cfg ArithmeticStandardChainSyntax.chain_rename)
 (rn g i)(m _ cost)ltac:(lift m red ArithmeticStandardProgram.fact_rename)).
Defined.
Definition output G n t H d old Z:=forall J g new Q,mv G J g->derives J(conditions Q)->derives J(nf Q(rn g n)new)->
 path J(rn g n)filler(rn g t)(rn g H)(rn g d)(rn g old)new->derives J(rename_formula g Z).

Lemma normal_path G P n t H d old new Z (mp:derives G(conditions P))(h:derives G(nf P(Succ n)H))
 (u:derives G(seen false P n filler))(p:path G n filler t H d old new)(go:output G n t H d old Z):derives G Z.
Proof.
 destruct p as [W R mr src dest A B C D Ro N F T cfg i cost red].
 eapply(ArithmeticAtomicContractumObserver.fresh G P W R H n Zero filler new Z mp mr dest h u(zero _ _)).
 intros J g Q m q norm. apply(go J g(rn g new)Q m q norm).
 exact(path_later _ _ _ _ _ _ _ _ _ _ m(ArithmeticFusedSymbolicReadPath.Path _ _ _ _ _ _ _ _ W R mr src dest A B C D Ro N F T cfg i cost red)).
Qed.
Lemma at_model G P M n old t H d W R Z (mp:derives G(conditions P))(mm:derives G(conditions M))
 (rd:derives G(read P(Succ n)t d H))(mr:derives G(model W R(Succ W)))(sh:derives G(fact R(Succ W)Shift[Zero;old;t]))
 (h:derives G(nf M(Succ n)H))(u:derives G(seen false M n filler))(su:sc G n filler)(go:output G n t H d old Z):derives G Z.
Proof.
 eapply(ArithmeticFusedResidentLoweredPath.from_read G P n filler old t H d W R Z mp rd su mr sh).
 intros J g new m p.
 eapply(normal_path J(rename_parameters g M)(rn g n)(rn g t)(rn g H)(rn g d)(rn g old)new(rename_formula g Z)
 ltac:(lift m mm conditions_rename)ltac:(lift m h ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(unfold seen in u;lift m u fact_rename)p).
 intros K f new1 Q mh mq nrm pp;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite !rename_term_comp in pp;rewrite rename_term_comp in nrm.
 exact(go K _ new1 Q(ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh)mq nrm pp).
Qed.

Theorem from_read G P n old t H d W R Z (mp:derives G(conditions P))(rd:derives G(read P(Succ n)t d H))
 (mr:derives G(model W R(Succ W)))(sh:derives G(fact R(Succ W)Shift[Zero;old;t]))(go:output G n t H d old Z):derives G Z.
Proof.
 pose(v:=sum[Succ n;H]). pose(w:=sum[it 128 v;invoke Natural [nc 0;Zero];invoke Scope[n;filler];query atom[n;filler]]).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J g Ro N T A m _ _ _ _ cfg.
 pose(M:=ArithmeticTypedModelSyntax.instance(rn g w)Ro N T A). pose(orig:=original_model J M cfg).
 assert(space:derives J(Le(it 128(rn g v))(rn g w)))by(rewrite <-ArithmeticTermTowerBounds.iterate_rename;apply(m(Le _ w));unfold w;ArithmeticFusedZeroSelection.pick).
 assert(number:derives J(fact Ro(Succ(syntax_bound M))Natural[nc 0;Zero])).
 {eapply ArithmeticNumericConstructors.zero;[exact orig|eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];apply(m(Le(invoke Natural[nc 0;Zero])w));unfold w;ArithmeticFusedZeroSelection.pick]. }
 assert(scope:derives J(fact Ro(Succ(syntax_bound M))Scope[rn g n;filler])).
 {eapply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ Zero);[exact orig|exact number|apply eq_reflexivity|].
  eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];apply(m(Le(invoke Scope[n;filler])w));unfold w;ArithmeticFusedZeroSelection.pick. }
 assert(atomic:derives J(seen false M(rn g n)filler)).
 {eapply(ArithmeticNormalConstructors.leaf J false);[exact(normal_model _ _ cfg)|exact scope|].
  eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];apply(m(Le(query atom[n;filler])w));unfold w;ArithmeticFusedZeroSelection.pick. }
 pose(p:=ltac:(lift m mp conditions_rename):derives J(conditions(rename_parameters g P))).
 pose(r:=ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename):derives J(read(rename_parameters g P)(Succ(rn g n))(rn g t)(rn g d)(rn g H))).
 pose(norm:=ArithmeticFusedCalleeReadNormal.from_read J(rename_parameters g P)M(rn g v)(Succ(rn g n))(rn g t)(rn g d)(rn g H)p cfg
 (transitive _ _ _ _ space(ArithmeticTypedModelSyntax.syntax_cover _ _))(transitive _ _ _ _ space(ArithmeticTypedModelSyntax.normal_cover _ _))
 ltac:(apply(m(Le(Succ n)v));unfold v;ArithmeticFusedZeroSelection.pick)ltac:(apply(m(Le H v));unfold v;ArithmeticFusedZeroSelection.pick)r).
 eapply(at_model J(rename_parameters g P)M(rn g n)(rn g old)(rn g t)(rn g H)(rn g d)(rn g W)(rn g R)(rename_formula g Z)p cfg r
 ltac:(lift m mr model_rename)ltac:(lift m sh fact_rename)norm atomic).
 - exists(syntax_bound M),Ro;split;assumption.
 - intros K f new Q mh mq nh pp;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   rewrite !rename_term_comp in pp;rewrite rename_term_comp in nh.
   exact(go K _ new Q(ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh)mq nh pp).
Qed.
End ArithmeticFusedResidentLoweredNormal.
Print Assumptions ArithmeticFusedResidentLoweredNormal.from_read.
