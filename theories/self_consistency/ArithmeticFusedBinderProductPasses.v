(** Both projected component histories use the same pass tables and
    the same paid last digit as their parent product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile
 ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticGreedyProductProjection ArithmeticGreedyProductFunding
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticParallelRoundResources
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution ArithmeticTowerLocalPrefix ArithmeticTowerPrefixDigits
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticTermTowerBounds.
Module ArithmeticFusedBinderProductPasses.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi).
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value. Local Abbreviation first:=ArithmeticProjectedSweepWindow.start_at.
Local Abbreviation final:=ArithmeticProjectedSweepWindow.end_at. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result.
Local Abbreviation projected:=ArithmeticGreedyProductProjection.projected. Local Abbreviation fields:=ArithmeticGreedyProductProjection.fields.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Definition project G e mid len v p n raw a b z H (w:paid G e mid len v)(tables:derives G(ready(dst v)p))
 (scoped:sc G n raw)(price:derives G(Le(Add n raw)(start mid)))(shape:derives G(Eq raw(pi a b)))
 (tr:derives G(trace(dst v)p n raw len z H)):derives G(projected(runs(dst v))(p 4)n a b z len).
Proof.
 destruct scoped as [W [R [mr sy]]]. destruct w as [tower room initial last count bound].
 pose(path:=and_left _ _ _ tr).
 assert(hh:derives G(hist(runs(dst v))(p 4)n(pi a b)z len H)).
 { apply and_intro;[exact(and_left _ _ _ path)|apply and_intro;[exact(and_left _ _ _(and_right _ _ _ path))|apply and_intro]].
   - exact(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ path).
   - apply and_intro;[eapply ArithmeticLambdaWorkerProfile.digit_value;[exact shape|eapply ArithmeticNormalHistorySyntax.last;exact path]|eapply ArithmeticNormalHistorySyntax.trace_rows;exact path]. }
 assert(scope0:derives G(fact R(Succ W)Scope[n;pi a b]))by(eapply ArithmeticFactTransport.transport;[|exact sy];eqs).
 pose(sz:=left_equality _ _ _ _ (addition_right G raw(pi a b)n shape)price).
 eapply(ArithmeticTowerLocalPrefix.with_prefix G(e 3)(e 4)(e 5)(e 6)(final mid len)(dst v));[exact tower|exact room|exact last|].
 intros J f m U tw data;rewrite ArithmeticGreedyProductProjection.projected_rename,ArithmeticParallelPassBounds.runs_rename.
 pose(P:=act f p). pose(V:=rn f(dst v)). pose(pp:=shared V P).
 pose proof(m _ tables)as tab;rewrite ArithmeticParallelPassBounds.ready_rename in tab.
 pose proof(m _ hh)as walk;rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticParallelPassBounds.runs_rename,ArithmeticBinaryConstructors.binary_rename in walk.
 pose proof(m _ scope0)as ss;rewrite fact_rename in ss;cbn[map]in ss;rewrite ArithmeticBinaryConstructors.binary_rename in ss.
 pose proof(m _ sz)as cost;cbn[rename_formula rename_term]in cost;rewrite ArithmeticBinaryConstructors.binary_rename in cost.
 pose proof(m _ count)as cc;cbn[rename_formula]in cc;rewrite ArithmeticProjectedSweepTerms.last_ren in cc.
 eapply(ArithmeticGreedyProductFunding.local J(rn f W)(rn f R)(rn f(final mid len))V(Succ V)U(rn f(first mid))(rn f(start mid))(rn f len)(rn f n)(rn f a)(rn f b)(rn f z)(rn f H)pp P);
 [lift m mr model_rename|exact tab|exact(ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tab)|exact tw|exact cc| |exact cost|exact ss|exact walk].
 eapply ArithmeticTowerPrefixDigits.retrieve;[exact data|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact cc]|lift m initial ArithmeticBoundedDigitSubstitution.bounded_digit_rename].
Qed.
Definition unpack G v p n a b z len ca cb ha hb
 (end_size:derives G(Le(Add n z)(dst v)))(parts:derives G(fields(runs(dst v))(p 4)n a b z len ca cb ha hb)):
 derives G(And(trace(dst v)p n a len ca ha)(trace(dst v)p(Succ n)b len cb hb)).
Proof.
 pose(eq:=and_left _ _ _ parts). pose(cost:=left_equality _ _ _ _ (addition_right _ z(pi ca cb)n eq)end_size).
 apply and_intro;apply and_intro.
 - exact(and_left _ _ _(and_right _ _ _ parts)).
 - eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact cost].
 - exact(and_right _ _ _(and_right _ _ _ parts)).
 - exact(ArithmeticGreedyProductFunding.body_size _ _ _ _ _ cost).
Qed.
End ArithmeticFusedBinderProductPasses.
Print Assumptions ArithmeticFusedBinderProductPasses.project.
Print Assumptions ArithmeticFusedBinderProductPasses.unpack.
