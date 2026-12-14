(** Compare a caller's two physical readings with the actual projected
    suffix after a development. The callee supplies its own component
    formations and its own, strictly smaller, read scripts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSuperdevelopment ArithmeticSuperdevelopmentBinder ArithmeticGuardedHeadStorePath
 ArithmeticGreedyBetaInterfaces ArithmeticGuardedDevelopedGrades ArithmeticGreedyProductProjection ArithmeticGreedyProductGrades ArithmeticProjectedRawInput
 ArithmeticParallelPassObservation ArithmeticFusedSymbolicPlateauSweep ArithmeticNormalHistorySyntax ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceProductTyping ArithmeticFusedHigherCalleeHistory ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticFusedMarkedCallerReturn ArithmeticCapturedBinderRead ArithmeticCapturedBinderRows ArithmeticCapturedLowerEntry ArithmeticSourceModelWitnesses
 ArithmeticDigitBounds ArithmeticTypedSourcePackets ArithmeticTypedEnvironmentSyntax ArithmeticFusedMarkedCalleeGrades ArithmeticRankedLookupInterfaces ArithmeticDevelopedClassifierGrades.
Module ArithmeticFusedCalleeExposureGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation optional:=ArithmeticSuperdevelopmentBinder.observed. Local Abbreviation graph:=ArithmeticSuperdevelopment.model.
Local Abbreviation pr:=ArithmeticGreedyProductProjection.projected. Local Abbreviation witness:=ArithmeticGreedyProductGrades.reading.
Local Abbreviation src:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation parts:=ArithmeticTypedSourceProductTyping.components.
Local Abbreviation left:=ArithmeticFusedSymbolicResidualProduct.left. Local Abbreviation right:=ArithmeticFusedSymbolicResidualProduct.right.
Local Abbreviation lhs:=ArithmeticFusedSymbolicResidualProduct.left_after. Local Abbreviation rhs:=ArithmeticFusedSymbolicResidualProduct.right_after.
Local Abbreviation count:=ArithmeticFusedSymbolicResidualProduct.actual_count. Local Abbreviation exp0:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation readings:=ArithmeticFusedHigherCalleeHistory.observed_components.

Lemma projected G M pass root W R V H n D A B U T z a b c e sa i sb k total ga gb len word suffix
 (mm:derives G(conditions M))(mr:derives G(model W R(Succ W)))(ms:derives G(graph V R(Succ W)H))
 (sA:sc G n A)(sB:sc G(Succ n)B)(ea:derives G(optional V H n A U))(eb:derives G(optional V H(Succ n)B T))
 (source:src G root n D A B(pi a b)len word a b ga gb)(fp:derives G(frame pass))
 (physical:derives G(pr(pass 0)(pass 5)n U T z suffix))(shape:derives G(Eq z(pi c e)))
 (formed:derives G(parts M n D c e total sa i sb k)):derives G(And(Eq a c)(And(Eq b e)(And(Eq ga i)(Eq gb k)))).
Proof.
 eapply(ArithmeticGreedyProductProjection.open_projected _ _ _ _ _ _ _ _ _ physical);intros J f dom cod hd hc m obs.
 pose proof(m _ shape)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 pose(shape2:=transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ obs))eq0).
 pose(p1:=ren f pass). pose(M1:=rename_parameters f M).
 pose(ma:=ArithmeticFusedSymbolicPlateauSweep.rename_history J p1(rn f n)(rn f U)(rn f U)dom(rn f c)(rn f suffix)hd(eq_reflexivity _ _)
 (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ shape2)(and_left _ _ _ (and_right _ _ _ obs))).
 pose(mb:=ArithmeticFusedSymbolicPlateauSweep.rename_history J p1(Succ(rn f n))(rn f T)(rn f T)cod(rn f e)(rn f suffix)hc(eq_reflexivity _ _)
 (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ shape2)(and_right _ _ _ (and_right _ _ _ obs))).
 pose proof(m _ formed)as ds;rewrite ArithmeticTypedSourceProductTyping.components_rename in ds.
 pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)). pose(fp1:=ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename):derives J(frame p1)).
 assert(da:witness J M1 p1(rn f n)(rn f D)(rn f U)(rn f c)(rn f sa)(rn f i)(rn f suffix)hd).
 {constructor;[exact mm1|exact fp1|field ds|apply and_intro;field ds|exact ma]. }
 assert(db:witness J M1 p1(Succ(rn f n))(xt(rn f D)(rn f c))(rn f T)(rn f e)(rn f sb)(rn f k)(rn f suffix)hc).
 {constructor;[exact mm1|exact fp1|field ds|apply and_intro;field ds|exact mb]. }
 pose(orig:=ArithmeticFusedMarkedCallerReturn.interface_up _ _ _ _ _ _ _ _ _ _ _ _ source J f m).
 destruct orig as [first walk P p asort al aL ar Q q bsort bl bL br].
 eapply(ArithmeticGuardedDevelopedGrades.components J(rn f W)(rn f R)(rn f V)(rn f H)(rn f n)(rn f D)(rn f A)(rn f B)(rn f U)(rn f T)
 (rn f a)(rn f b)(rn f c)(rn f e)P M1 Q M1 p p1 q p1 asort(rn f sa)bsort(rn f sb)(rn f ga)(rn f i)(rn f gb)(rn f k)al(rn f suffix)bl(rn f suffix)aL hd bL hc);
 [lift m mr model_rename|lift m ms ArithmeticSuperdevelopment.model_rename|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sA)|
 exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sB)|lift m ea ArithmeticSuperdevelopmentBinder.observed_rename|lift m eb ArithmeticSuperdevelopmentBinder.observed_rename|
 exact ar|exact da|exact br|exact db].
Qed.

Theorem at_row G Q s body x h y j old new A B depth root a b ga gb len word pass suffix X
 (mq:derives G(conditions Q))(r:derives G(row Q s body x h y j))(ad:adv G(s 0)(s 4)(s 2)old new)(e:exp0 G(s 0)old new A B depth)
 (scopeA:sc G(s 0)(left _ _ _ _ _ _ _ e))(scopeB:sc G(Succ(s 0))(right _ _ _ _ _ _ _ e))
 (original:src G root(s 0)(s 1)(left _ _ _ _ _ _ _ e)(right _ _ _ _ _ _ _ e)(pi a b)len word a b ga gb)
 (fp:derives G(frame pass))(physical:derives G(pr(pass 0)(pass 5)(s 0)(lhs _ _ _ _ _ _ _ e)(rhs _ _ _ _ _ _ _ e)(s 6)suffix))
 (go:forall J f M price dl dr c v ca i cb k,mv G J f->derives J(conditions M)->
 derives J(Le(Add(rn f(count _ _ _ _ _ _ _ e))price)(rn f j))->derives J(And(Le(Succ dl)(rn f j))(Le(Succ dr)(rn f j)))->
 derives J(Eq(rn f(s 6))(pi c v))->derives J(And(Eq(rn f a)c)(And(Eq(rn f b)v)(And(Eq(rn f ga)i)(Eq(rn f gb)k))))->
 derives J(readings M(rn f(s 0))(rn f(s 1))(rn f(s 10))(rn f(lhs _ _ _ _ _ _ _ e))(rn f(rhs _ _ _ _ _ _ _ e))c v dl dr ca i cb k)->
 derives J(rename_formula f X)):derives G X.
Proof.
 destruct e as [W0 N0 C S0 R0 T0 H0 E0 chain left0 right0 i0 j0 length fee head ds cs l' r' ct path budget ea eb].
 destruct path as [W R V H N T C1 E mr ms mn mh bound step residual].
 eapply(ArithmeticFusedHigherCalleeHistory.at_row G Q s body x h y j old new A B depth _ mq r ad
 (ArithmeticFusedSymbolicResidualProduct.Exposed _ _ _ _ _ _ _ W0 N0 C S0 R0 T0 H0 E0 chain left0 right0 i0 j0 length fee head ds cs l' r' ct
 (ArithmeticGuardedHeadStorePath.Path _ _ _ _ _ _ _ W R V H N T C1 E mr ms mn mh bound step residual)budget ea eb)).
 intros J f M price dl dr c v ca i cb k m mm paid script shape seen.
 pose(sm:=ArithmeticCapturedBinderRows.scripts J false price dl dr script).
 pose(cap:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left J(rn f ct)price)paid).
 eapply(go J f M price dl dr c v ca i cb k m mm paid);[apply and_intro;eapply transitive;[exact(and_left _ _ _ sm)|exact cap|exact(and_right _ _ _ sm)|exact cap]|exact shape| |exact seen].
 eapply(projected J M(ren f pass)(ren f root)(rn f W)(rn f R)(rn f V)(rn f H)(rn f(s 0))(rn f(s 1))(rn f left0)(rn f right0)(rn f l')(rn f r')
 (rn f(s 6))(rn f a)(rn f b)c v ca i cb k(rn f(s 10))(rn f ga)(rn f gb)(rn f len)(rn f word)(rn f suffix)mm
 ltac:(lift m mr model_rename)ltac:(lift m ms ArithmeticSuperdevelopment.model_rename)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scopeA)
 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scopeB)ltac:(lift m ea ArithmeticSuperdevelopmentBinder.observed_rename)ltac:(lift m eb ArithmeticSuperdevelopmentBinder.observed_rename)
 (ArithmeticFusedMarkedCallerReturn.interface_up _ _ _ _ _ _ _ _ _ _ _ _ original J f m)ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)
 ltac:(lift m physical ArithmeticGreedyProductProjection.projected_rename)shape(and_right _ _ _ (and_right _ _ _ seen))).
Qed.
End ArithmeticFusedCalleeExposureGrades.
Print Assumptions ArithmeticFusedCalleeExposureGrades.at_row.
