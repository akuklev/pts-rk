(** The raw heads named by the callee comparison may live in large path
    tables. Bound their actual syntax using the start and the counted path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticHeadPathDataBounds ArithmeticHeadPathProgram
 ArithmeticProjectedRawInput ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticCountedModelCarrier
 ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions ArithmeticDomainSyntax ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax
 ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicClassifierAdvance ArithmeticGuardedHeadStorePath ArithmeticBinaryConstructors ArithmeticCallBounds.
Module ArithmeticFusedCalleeHeadBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation norm W R N T:=(ArithmeticNormalizedFacts.model N R(Succ W)T(Succ N)).
Local Abbreviation head N T P H:=(ArithmeticHeadPathProgram.model P T(Succ N)H). Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Opaque iterate.
Lemma in_checker G M W R N T P H n t j u v (mm:derives G(conditions M))
 (mr:derives G(model W R(Succ W)))(mn:derives G(norm W R N T))(mh:derives G(head N T P H))
 (bw:derives G(Le W(syntax_bound M)))(bn:derives G(Le N(normal_bound M)))
 (scope:derives G(fact(syntax_table M)(Succ(syntax_bound M))Scope[n;t]))(path:derives G(hp P H n t j u))
 (nn:derives G(Le n v))(tt0:derives G(Le t v))(jj:derives G(Le j v)):derives G(Le u(iterate 78 v)).
Proof.
 eapply ex_elim;[exact(ArithmeticHeadPathProgram.exists_model G P(normal_table M)(Succ(normal_bound M)))|].
 match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(J:=F::C);pose(ready:=and_right _ _ _ (here C F))end.
 pose(M1:=rename_parameters S M). pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose(mr1:=ltac:(lift m mr model_rename):derives J(model(rn S W)(rn S R)(Succ(rn S W)))).
 pose(incl:=ArithmeticModelCarrier.original_included _ _ _ _ _ (m _ bw)mr1(original_model _ M1 mm1)).
 pose(aux:=ArithmeticRelativeModelCarrier.included_models J ArithmeticNormalizedProgram.program(rn S N)(normal_bound M1)(rn S R)(Succ(rn S W))(syntax_table M1)(Succ(syntax_bound M1))
 (rn S T)(normal_table M1)(m _ bn)(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (m _ bw))incl ltac:(lift m mn ArithmeticNormalizedFacts.model_rename)(normal_model _ _ mm1)).
 pose(transferred:=ArithmeticCountedModelCarrier.head J(rn S P)(rn S H)(rn S N)(rn S T)(rn S P)(Var 0)(normal_bound M1)(normal_table M1)
 (rn S n)(rn S t)(rn S j)(rn S u)(reflexive _ _)(m _ bn)aux ltac:(lift m mh ArithmeticHeadPathProgram.model_rename)ready ltac:(lift m path ArithmeticHeadPathProgram.fact_rename)).
 unfold shift_formula;cbn[rename_formula];rewrite iterate_rename.
 change 78 with ArithmeticHeadPathDataBounds.fixed_height.
 eapply ArithmeticHeadPathDataBounds.path_bound;[exact(original_model _ _ mm1)|exact(normal_model _ _ mm1)|exact ready|lift m scope fact_rename|exact transferred|exact(m _ nn)|exact(m _ tt0)|exact(m _ jj)].
Qed.

Theorem from_scope G W R N T P H n t j u v
 (mr:derives G(model W R(Succ W)))(mn:derives G(norm W R N T))(mh:derives G(head N T P H))
 (scope:sc G n t)(path:derives G(hp P H n t j u))(nn:derives G(Le n v))(tt0:derives G(Le t v))(jj:derives G(Le j v)):
 derives G(Le u(iterate 78 v)).
Proof.
 destruct scope as [C[S0[mc scoped]]]. pose(w:=ArithmeticFusedZeroSelection.sum[W;N;C]).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J f raw normal0 ty work m _ _ _ _ big.
 pose(M:=ArithmeticTypedModelSyntax.instance(rn f w)raw normal0 ty work).
 assert(small:forall a,ArithmeticFusedZeroSelection.position a [W;N;C]->derives J(Le(rn f a)(rn f w))).
 {intros a loc;exact(m _ (ArithmeticFusedZeroSelection.component G [W;N;C] a loc)). }
 assert(cw:derives J(Le(rn f C)(syntax_bound M))).
 {eapply transitive;[apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|apply ArithmeticTypedModelSyntax.syntax_cover]. }
 pose(c:=ArithmeticModelCarrier.original_fact J(rn f C)(syntax_bound M)(rn f S0)(syntax_table M)Scope[rn f n;rn f t]cw ltac:(lift m mc model_rename)(original_model _ _ big)ltac:(lift m scoped fact_rename)).
 cbn[rename_formula];rewrite iterate_rename.
 eapply(in_checker J M(rn f W)(rn f R)(rn f N)(rn f T)(rn f P)(rn f H)(rn f n)(rn f t)(rn f j)(rn f u)(rn f v)big
 ltac:(lift m mr model_rename)ltac:(lift m mn ArithmeticNormalizedFacts.model_rename)ltac:(lift m mh ArithmeticHeadPathProgram.model_rename)).
 - eapply transitive;[apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|apply ArithmeticTypedModelSyntax.syntax_cover].
 - eapply transitive;[apply small;repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|apply ArithmeticTypedModelSyntax.normal_cover].
 - exact c.
 - lift m path ArithmeticHeadPathProgram.fact_rename.
 - exact(m _ nn).
 - exact(m _ tt0).
 - exact(m _ jj).
Qed.
Local Abbreviation exp0:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation count:=ArithmeticFusedSymbolicResidualProduct.actual_count. Local Abbreviation lhs:=ArithmeticFusedSymbolicResidualProduct.left_after.
Local Abbreviation rhs:=ArithmeticFusedSymbolicResidualProduct.right_after.
Theorem components G n old new A B depth v(e:exp0 G n old new A B depth)(scope:sc G n new)
 (nn:derives G(Le n v))(raw:derives G(Le new v))(steps:derives G(Le(count _ _ _ _ _ _ _ e)v)):
 derives G(And(Le(lhs _ _ _ _ _ _ _ e)(iterate 78 v))(Le(rhs _ _ _ _ _ _ _ e)(iterate 78 v))).
Proof.
 destruct e as [W0 N0 C S0 R0 T0 H0 E0 chain left right i0 j0 length fee original ds cs a b ct path budget ea eb].
 destruct path as [W R V H N T P D mr ms mn mh limit step end0].
 pose(cap:=from_scope G W R N T P D n new ct(binary TPi a b)v mr mn mh scope end0 nn raw steps).
 apply and_intro;eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact cap|
 apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|exact cap].
Qed.
End ArithmeticFusedCalleeHeadBounds.
Print Assumptions ArithmeticFusedCalleeHeadBounds.components.
