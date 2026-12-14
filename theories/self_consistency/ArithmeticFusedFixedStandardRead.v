(** Forward a paid read along an independently certified standard reduction.
    The six numerical fields determine the destination space. Auxiliary
    tables may be constructed outside both of the named checkers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticTypedModelSyntax ArithmeticFusedZeroSelection ArithmeticStandardChainSyntax ArithmeticStandardChainTransport ArithmeticStandardProgram
 ArithmeticReadbackCommonChain ArithmeticUniformSubstitutionReadback ArithmeticFusedSymbolicReadSubstitution ArithmeticProjectedRawInput ArithmeticModelCarrier
 ArithmeticElementaryReadbackForwardSyntax ArithmeticElementaryReadbackForward ArithmeticElementaryForwardCapacity ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForwardSyntax ArithmeticTermTowerBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticSourceSubstitutionReadbackPrice.
Module ArithmeticFusedFixedStandardRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation cm:=ArithmeticStandardChainSyntax.common. Local Abbreviation path:=ArithmeticStandardProgram.fact.
Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation co:=ArithmeticReadbackCommonChain.result.

Local Abbreviation limit:=ArithmeticElementaryForwardCapacity.limit.
Local Abbreviation lift0:=ArithmeticSourceModelWitnesses.under_binder.
Local Abbreviation bound:=ArithmeticTermTowerBounds.iterate.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition receipt K w n u z:=ArithmeticBoundedQuantifierBlocks.exists_block 1 w
 (read(up_parameters 1 K)(ArithmeticClauseFormula.up 1 n)(ArithmeticClauseFormula.up 1 u)(Var 0)(ArithmeticClauseFormula.up 1 z)).
Lemma receipt_ren K w n u z f:rename_formula f(receipt K w n u z)=receipt(rename_parameters f K)(rn f w)(rn f n)(rn f u)(rn f z).
Proof. unfold receipt;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticTypedSourcePackets.read_rename,
 up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition fields w n t d z j u:=And(Le n w)(And(Le t w)(And(Le d w)(And(Le z w)(And(Le j w)(Le u w))))).
Lemma fields_ren w n t d z j u f:rename_formula f(fields w n t d z j u)=fields(rn f w)(rn f n)(rn f t)(rn f d)(rn f z)(rn f j)(rn f u).
Proof. reflexivity. Qed.
Lemma observed G M w n t d z j u (rd:derives G(read M n t d z))(cap:derives G(Le(normal_bound M)w))
 (cost:derives G(Le j w))(end0:derives G(Le u w)):derives G(fields w n t d z j u).
Proof. pose(b:=fun i=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G M n t d z i rd)cap).
 unfold fields;repeat first[exact(b 0)|exact(b 1)|exact(b 2)|exact(b 3)|exact cost|exact end0|apply and_intro]. Qed.

Lemma fixed G K W R N H S0 w n t d z j u
 (mk:derives G(conditions K))(common:derives G(cm W R N H S0))(start:derives G(co W R N S0 n t d z))
 (scope:derives G(fact R(Succ W)Scope[n;u]))(reach:derives G(path W S0 n t j u))
 (size:derives G(fields w n t d z j u))(bs:derives G(Le(limit w)(syntax_bound K)))(bn:derives G(Le(limit w)(normal_bound K))):
 derives G(receipt K(limit w)n u z).
Proof.
 pose(v:=fun i:nat=>nth i[W;R;N;H;S0;n;t;d;z;j;u;syntax_bound K;syntax_table K;normal_bound K;normal_table K]Zero).
 assert(input:derives G(ArithmeticElementaryReadbackForwardSyntax.inputs v))by(apply and_intro;[exact common|apply and_intro;[exact start|apply and_intro;assumption]]).
 pose(counted:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ start))).
 eapply ex_elim;[exact counted|];unfold shift_formula;rewrite receipt_ren,ArithmeticElementaryForwardCapacity.limit_rename.
 match goal with |-derives (?A::?C) _=>pose(m:=lift0 G A);pose(row:=here C A);pose(J:=A::C)end.
 pose(Q:=rename_parameters Datatypes.S K). pose(f:=fun i=>shift_term(v i)).
 pose(p:=ArithmeticElementaryReadbackForwardSyntax.parameters f (Var 0)).
 pose proof(m _ size)as bounds;rewrite fields_ren in bounds.
 eapply(ArithmeticElementaryForwardCapacity.construct J p(shift_term w)).
 - eapply(ArithmeticElementaryReadbackForward.ready _ f (Var 0));[lift m input ArithmeticElementaryReadbackForwardSyntax.inputs_rename|exact(and_right _ _ _ row)].
 - unfold ArithmeticElementaryForwardCapacity.fields;repeat first[solve[field bounds]|apply and_intro|eapply transitive;[exact(and_left _ _ _ row)|field bounds]].
 - apply(original_model _ Q);lift m mk conditions_rename.
 - apply(normal_model _ Q);lift m mk conditions_rename.
 - pose proof(m _ bs)as h;cbn[rename_formula]in h;rewrite ArithmeticElementaryForwardCapacity.limit_rename in h;exact h.
 - pose proof(m _ bn)as h;cbn[rename_formula]in h;rewrite ArithmeticElementaryForwardCapacity.limit_rename in h;exact h.
Qed.
Theorem along G P K w A B C D R N H S n t d z i u (mp:derives G(conditions P))(start:derives G(read P n t d z))
 (m:derives G(chain A B C D R N H S))(reach:derives G(path D S n t i u))(su:sc G n u)
 (mk:derives G(conditions K))(bounds:derives G(fields w n t d z i u))
 (bs:derives G(Le(limit w)(syntax_bound K)))(bn:derives G(Le(limit w)(normal_bound K))):derives G(receipt K(limit w)n u z).
Proof.
 destruct su as [L [Y [my sy]]]. pose(W:=sum[A;B;C;D;L;ArithmeticReadbackCommonChain.limit (syntax_bound P)(normal_bound P)]).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G W (receipt K(limit w)n u z));intros J f U F V T move common.
 pose(P0:=rename_parameters f P).
 assert(incl:derives J(ArithmeticStandardChainSyntax.covers(rn f W)(rn f A)(rn f B)(rn f C)(rn f D))).
 {unfold ArithmeticStandardChainSyntax.covers;repeat first[apply and_intro|apply(move(Le A W));unfold W;ArithmeticFusedZeroSelection.pick|
 apply(move(Le B W));unfold W;ArithmeticFusedZeroSelection.pick|apply(move(Le C W));unfold W;ArithmeticFusedZeroSelection.pick|apply(move(Le D W));unfold W;ArithmeticFusedZeroSelection.pick]. }
 pose(walk:=ArithmeticStandardChainTransport.standard_fact J(rn f A)(rn f B)(rn f C)(rn f D)(rn f R)(rn f N)(rn f H)(rn f S)(rn f W)U F V T(rn f n)(rn f t)(rn f i)(rn f u)
 ltac:(lift move m ArithmeticStandardChainSyntax.chain_rename)common incl ltac:(lift move reach ArithmeticStandardProgram.fact_rename)).
 pose(scope:=ArithmeticModelCarrier.original_fact J(rn f L)(rn f W)(rn f Y)U Scope[rn f n;rn f u]ltac:(apply(move(Le L W));unfold W;ArithmeticFusedZeroSelection.pick)
 ltac:(lift move my model_rename)(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ common) ltac:(lift move sy fact_rename)).
 pose proof(move _ mp)as m0;rewrite conditions_rename in m0.
 assert(input:derives J(ArithmeticReadbackCommonChain.input (syntax_bound P0)(normal_bound P0)(syntax_table P0)(normal_table P0)(rn f n)(rn f t)(rn f d)(rn f z))) by
 (apply and_intro;[exact(original_model _ _ m0)|apply and_intro;[exact(normal_model _ _ m0)|lift move start ArithmeticTypedSourcePackets.read_rename]]).
 assert(paid:derives J(Le(ArithmeticReadbackCommonChain.limit(syntax_bound P0)(normal_bound P0))(rn f W))).
 {change (derives J(Le(ArithmeticReadbackCommonChain.limit(rn f(syntax_bound P))(rn f(normal_bound P)))(rn f W)));
 rewrite <-ArithmeticUniformSubstitutionReadback.readback_limit_rename;apply(move(Le _ W));unfold W;ArithmeticFusedZeroSelection.pick. }
 pose(copied:=ArithmeticReadbackCommonChain.export _ _ _ _ _ _ _ _ _ _ _ _ _ _ input common (ArithmeticUniformSubstitutionReadback.readback_capacity _ _ _ _ paid)).
 rewrite receipt_ren,ArithmeticElementaryForwardCapacity.limit_rename.
 eapply fixed;[lift move mk conditions_rename|exact common|exact copied|exact scope|exact walk|lift move bounds fields_ren| |].
 - pose proof(move _ bs)as b;cbn[rename_formula]in b;rewrite ArithmeticElementaryForwardCapacity.limit_rename in b;exact b.
 - pose proof(move _ bn)as b;cbn[rename_formula]in b;rewrite ArithmeticElementaryForwardCapacity.limit_rename in b;exact b.
Qed.
End ArithmeticFusedFixedStandardRead.
Print Assumptions ArithmeticFusedFixedStandardRead.along.
