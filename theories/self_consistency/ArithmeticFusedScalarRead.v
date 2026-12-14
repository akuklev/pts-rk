(** Realize a counted reduction to a normal form in a named read checker.
    The price uses the numerical context, source and count only. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticReadbackCommonChain ArithmeticStandardChainSyntax ArithmeticStandardProgram ArithmeticNormalizedFacts
 ArithmeticNormalizedProgram ArithmeticStandardReadbackBudget ArithmeticUniformStandardBound ArithmeticFixedStandardReadback ArithmeticOffsetReadbackBudget
 ArithmeticProjectedBinderHeight ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourcePackets ArithmeticFusedFixedStandardRead ArithmeticFusedCountedObserver ArithmeticSourceModelWitnesses.
Module ArithmeticFusedScalarRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation output:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation co:=ArithmeticReadbackCommonChain.result.
Local Abbreviation cm:=ArithmeticStandardChainSyntax.common. Local Abbreviation rn:=rename_term. Local Abbreviation std:=ArithmeticStandardProgram.fact.
Local Abbreviation cost:=(ArithmeticTermTowerBounds.iterate 552). Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Opaque it.

Lemma fixed G M w B R N H S n t j z (mm:derives G(conditions M))(m:derives G(cm B R N H S))
 (st:derives G(fact R(Succ B)Scope[n;t]))(path:derives G(std B S n t j z))
 (nf:derives G(ArithmeticNormalizedFacts.fact N(Succ B)ArithmeticNormalizedProgram.Normal[n;z]))
 (bn:derives G(Le n w))(bt:derives G(Le t w))(bj:derives G(Le j w))
 (ms:derives G(Le(cost w)(syntax_bound M)))(ma:derives G(Le(cost w)(normal_bound M))):derives G(output M(cost w)n t z).
Proof.
 pose(v:=fun i:nat=>nth i[B;R;B;N;B;H;B;S;n;t;j;z]Zero).
 assert(inp:derives G(ArithmeticStandardReadbackBudget.inputs v)).
 {unfold ArithmeticStandardReadbackBudget.inputs,ArithmeticUniformStandardBound.inputs;repeat first[solve[field m]|exact st|exact path|exact nf|apply and_intro]. }
 pose proof(ArithmeticFixedStandardReadback.tower_bound G w n t j bn bt bj)as cap;rewrite ArithmeticProjectedBinderHeight.readback_cost in cap.
 pose(cover:=transitive _ _ _ _ cap ms). pose(aux:=transitive _ _ _ _ cap ma).
 eapply ArithmeticOffsetReadbackBudget.enlarge_exists.
 - eapply transitive;[|exact cap];unfold ArithmeticFixedStandardReadback.limit;do 2(eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply reflexive.
 - eapply(ArithmeticFixedStandardReadback.construct G v(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)inp);
   [exact(original_model _ _ mm)|exact(normal_model _ _ mm)|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact cover]|].
   eapply transitive;[|exact aux];eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Qed.
Theorem from_packet G M w B n t d z (mm:derives G(conditions M))(p:derives G(ArithmeticFusedCountedObserver.packet B n t d z))
 (bn:derives G(Le n w))(bt:derives G(Le t w))(bd:derives G(Le d w))
 (ms:derives G(Le(cost w)(syntax_bound M)))(ma:derives G(Le(cost w)(normal_bound M))):derives G(output M(cost w)n t z).
Proof.
 eapply(ArithmeticFusedCountedObserver.use _ _ _ _ _ _ _ p);intros J f R N H S0 move m rd.
 pose(K:=rename_parameters f M). pose(ck:=ltac:(lift move mm conditions_rename):derives J(conditions K)).
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose proof(move _ ms)as bs;pose proof(move _ ma)as ba;cbn[rename_formula]in bs,ba;rewrite ArithmeticTermTowerBounds.iterate_rename in bs,ba.
 eapply ex_elim;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))|].
 match goal with |-derives (?A::?C) _=>pose(h:=ArithmeticSourceModelWitnesses.under_binder J A);pose(pt:=here C A)end.
 unfold shift_formula;rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose proof(h _ rd)as v;rewrite ArithmeticReadbackCommonChain.result_rename in v.
 eapply(fixed _ (rename_parameters Datatypes.S K)(rn Datatypes.S(rn f w))(rn Datatypes.S(rn f B))(rn Datatypes.S R)(rn Datatypes.S N)(rn Datatypes.S H)(rn Datatypes.S S0)
 (rn Datatypes.S(rn f n))(rn Datatypes.S(rn f t))(Var 0)(rn Datatypes.S(rn f z)));
 [lift h ck conditions_rename|lift h m ArithmeticStandardChainSyntax.common_rename|field v|exact(and_right _ _ _ pt)|field v|exact(h _ (move _ bn))|exact(h _ (move _ bt))|
 eapply transitive;[exact(and_left _ _ _ pt)|exact(h _ (move _ bd))]| |].
 - pose proof(h _ bs)as b;cbn[rename_formula]in b;rewrite ArithmeticTermTowerBounds.iterate_rename in b;exact b.
 - pose proof(h _ ba)as b;cbn[rename_formula]in b;rewrite ArithmeticTermTowerBounds.iterate_rename in b;exact b.
Qed.
End ArithmeticFusedScalarRead.
Print Assumptions ArithmeticFusedScalarRead.from_packet.
