(** Read the original operand in a named checker. Recover its scope
    backwards along the actual counted reduction, from the normality of
    its computed endpoint. The auxiliary tables do not enter the price. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticFusedResidentLoweredNormal
 ArithmeticFusedSymbolicReadPath ArithmeticFusedSymbolicReadSubstitution ArithmeticFusedZeroSelection ArithmeticDomainSyntax
 ArithmeticFusedScalarRead ArithmeticFusedFixedStandardRead ArithmeticStandardChainSyntax ArithmeticStandardChainTransport ArithmeticStandardProgram
 ArithmeticStandardScopes ArithmeticReadbackScopeBounds ArithmeticAuxiliaryScope ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticTermTowerBounds ArithmeticCallSyntax.
Module ArithmeticFusedResidentLoweredRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cost:=(ArithmeticTermTowerBounds.iterate 552).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation path:=ArithmeticFusedSymbolicReadPath.path. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation output:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation lim:=ArithmeticReadbackScopeBounds.limit.
Local Abbreviation filler:=(unary TSort(nc 0)).
Local Ltac tower m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite ArithmeticTermTowerBounds.iterate_rename in z;exact z.
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma fixed G Q M v n U t H d old new (mq:derives G(conditions Q))(mm:derives G(conditions M))(norm:derives G(nf Q n new))
 (p:path G n U t H d old new)(nn:derives G(Le n v))(tt0:derives G(Le old v))(dd:derives G(Le d v))
 (bs:derives G(Le(cost v)(syntax_bound M)))(bn:derives G(Le(cost v)(normal_bound M))):derives G(output M(cost v)n old new).
Proof.
 destruct p as [B0 R0 mr src dest A B C D R N F T cfg i small red].
 pose(E:=sum[A;B;C;D;syntax_bound Q;normal_bound Q;lim A B;lim Zero C;invoke Scope[n;new]]).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G E);intros J g Ro No Fo To m cm.
 pose(e:=rn g E). pose(K:=rename_parameters g Q). pose(q:=ltac:(lift m mq conditions_rename):derives J(conditions K)).
 pose(raw:=ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ cm). pose(aux:=ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ cm).
 pose proof(m _ cfg)as branch;rewrite ArithmeticStandardChainSyntax.chain_rename in branch.
 pose proof(m _ red)as walk;rewrite ArithmeticStandardProgram.fact_rename in walk.
 pose proof(m _ norm)as normal;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in normal.
 assert(cover:derives J(ArithmeticStandardChainSyntax.covers e(rn g A)(rn g B)(rn g C)(rn g D))).
 {unfold ArithmeticStandardChainSyntax.covers;repeat first[apply and_intro|apply(m(Le A E));unfold E;ArithmeticFusedZeroSelection.pick|
 apply(m(Le B E));unfold E;ArithmeticFusedZeroSelection.pick|apply(m(Le C E));unfold E;ArithmeticFusedZeroSelection.pick|apply(m(Le D E));unfold E;ArithmeticFusedZeroSelection.pick]. }
 pose(syn:=m(Le(syntax_bound Q)E)ltac:(unfold E;ArithmeticFusedZeroSelection.pick)).
 pose(nn0:=m(Le(normal_bound Q)E)ltac:(unfold E;ArithmeticFusedZeroSelection.pick)).
 assert(endpoint:derives J(fact Ro(Succ e)Scope[rn g n;rn g new])).
 {eapply(ArithmeticAuxiliaryScope.normal_scope J true _ _ _ _ _ _ (rn g n)(rn g new)syn(original_model _ _ q)raw(normal_model _ _ q)normal).
  pose proof(m(Le(invoke Scope[n;new])E)ltac:(unfold E;ArithmeticFusedZeroSelection.pick))as s;cbn[rename_formula]in s;rewrite ArithmeticCallSyntax.invoke_rename in s;exact s. }
 assert(start:derives J(fact Ro(Succ e)Scope[rn g n;rn g old])).
 {eapply(ArithmeticStandardScopes.source_scope J(rn g D)(rn g T)(rn g C)(rn g F)(rn g B)(rn g N)(rn g A)(rn g R)e Ro(rn g new)(rn g n)(rn g old)(rn g i)).
  - exact(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ branch).
  - exact raw.
  - exact(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ branch).
  - exact(ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ branch).
  - exact(ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ branch).
  - rewrite <-ArithmeticReadbackScopeBounds.limit_rename;apply(m(Le(lim A B)E));unfold E;ArithmeticFusedZeroSelection.pick.
  - change Zero with(rn g Zero)at 1;rewrite <-ArithmeticReadbackScopeBounds.limit_rename;apply(m(Le(lim Zero C)E));unfold E;ArithmeticFusedZeroSelection.pick.
  - exact walk. - exact endpoint. }
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename.
 eapply(ArithmeticFusedScalarRead.fixed J(rename_parameters g M)(rn g v)e Ro No Fo To(rn g n)(rn g old)(rn g i)(rn g new)ltac:(lift m mm conditions_rename)cm start).
 - exact(ArithmeticStandardChainTransport.standard_fact _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ branch cm cover walk).
 - exact(ArithmeticRelativeModelCarrier.two_model_fact J _ e _ e _ Ro _ No ArithmeticNormalizedProgram.Normal[rn g n;rn g new]nn0 syn(original_model _ _ q)raw(normal_model _ _ q)aux normal).
 - exact(m _ nn). - exact(m _ tt0). - exact(m _ (transitive _ _ _ _ small dd)). - tower m bs. - tower m bn.
Qed.

Theorem from_read G P M v n old t H d W R Z (mp:derives G(conditions P))(mm:derives G(conditions M))
 (rd:derives G(read P(Succ n)t d H))(mr:derives G(model W R(Succ W)))(sh:derives G(fact R(Succ W)Shift[Zero;old;t]))
 (nn:derives G(Le n v))(tt0:derives G(Le old v))(dd:derives G(Le d v))(bs:derives G(Le(cost v)(syntax_bound M)))(bn:derives G(Le(cost v)(normal_bound M)))
 (go:forall J g new,mv G J g->path J(rn g n)filler(rn g t)(rn g H)(rn g d)(rn g old)new->
 derives J(output(rename_parameters g M)(cost(rn g v))(rn g n)(rn g old)new)->derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply(ArithmeticFusedResidentLoweredNormal.from_read G P n old t H d W R Z mp rd mr sh).
 intros J g new Q m mq norm p;apply(go J g new m p).
 exact(fixed J Q(rename_parameters g M)(rn g v)(rn g n)filler(rn g t)(rn g H)(rn g d)(rn g old)new mq ltac:(lift m mm conditions_rename)norm p
 (m _ nn)(m _ tt0)(m _ dd)ltac:(tower m bs)ltac:(tower m bn)).
Qed.
End ArithmeticFusedResidentLoweredRead.
Print Assumptions ArithmeticFusedResidentLoweredRead.from_read.
