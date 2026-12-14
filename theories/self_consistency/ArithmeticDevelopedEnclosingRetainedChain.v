(** Follow the retained child of one physical beta through the real
    binder sweep in the following callee and the subsequent marked copy. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyFlow
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ArithmeticFusedOccurrenceCopySweep ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticDevelopedEnclosingRetainedLift ArithmeticDevelopedEnclosingRetainedPrices ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedOffsetLambda ArithmeticSelectedLambdaComparison ArithmeticSelectedStampWitness
 ArithmeticRankedOccurrenceInduction ArithmeticFusedPathDeclarationNestedReturn ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticRankedCompactRows ArithmeticDevelopedBinderAlignment ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedPathClosure ArithmeticDevelopedQueryPath.
Module ArithmeticDevelopedEnclosingRetainedChain.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField.
Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation firing:=ArithmeticFusedOccurrenceCopyFlow.firing.
Local Abbreviation obs:=ArithmeticFusedOccurrenceCopyFlow.observer.
Local Abbreviation input:=ArithmeticFusedOccurrenceCopyFlow.before.
Local Abbreviation output:=ArithmeticFusedOccurrenceCopyFlow.after.
Local Abbreviation price:=ArithmeticFusedOccurrenceCopyFlow.price.
Local Abbreviation label:=ArithmeticFusedOccurrenceCopyFlow.mark.
Local Abbreviation deco:=ArithmeticFusedOccurrenceCopySweep.decorated.
Local Abbreviation results:=ArithmeticUniformSweepSite.results.
Local Abbreviation binder:=(ArithmeticRankedRedexProgram.Binder true).
Local Abbreviation source:=ArithmeticRankedRedexCases.source.
Local Abbreviation stamp:=ArithmeticRankedRedexCases.stamp.

Theorem at_sweep G S N M p d v x y l r h j i k
 (ms:derives G(rank S))(bk:derives G(ArithmeticUniformStampObservers.models p))
 (before:derives G(reading S N(v 3)(v 5)i k))
 (children:derives G(results(deco M)p d binder v x y l r h j)):
 derives G(reading(pars p)(Succ(v 1))y r i k).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyInterface.sweep G S p N(Succ(v 1))(v 3)(v 5)y r i k ms bk before).
 eapply ArithmeticFusedOccurrenceCopySweep.edge_out;eapply and_left;do 2 eapply and_right;eapply and_right;exact children.
Qed.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation seed:=ArithmeticDevelopedOffsetLambda.certified.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rn:=rename_term.
Lemma at_input G X p s r d old F A t head fee lhs rhs n origin grant i j
 (fr:frame G p old s d r F)(mt:derives G(Eq(r 3)(lam A t)))(ml:derives G(Eq(r 11)(bind head fee lhs rhs)))
 (ms:derives G(rank(src X)))(start:derives G(seed(src X)n origin grant i j))
 (path:track G p n origin grant(Succ(Succ(s 1)))t rhs):
 derives G(reading(pars p)(Succ(Succ(s 1)))t rhs i j).
Proof.
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(row0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ view))).
 eapply(ArithmeticDevelopedEnclosingRetainedLift.child_row G p d(Succ(s 1))(r 3)(r 11)(r 13)(r 16)A t head fee lhs rhs _ bk row0 mt ml).
 intros K f g h more child;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 destruct(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ more path)as [[left right]route].
 pose proof(more _ start)as sd;rewrite ArithmeticDevelopedOffsetLambda.cert_ren in sd.
 pose proof(more _ bk)as obs1;rewrite ArithmeticUniformStampObservers.models_ren in obs1.
 eapply(ArithmeticDevelopedEnclosingRetainedPrices.at_history K(rx f X)(ren f p)(rn f n)(rn f origin)(rn f grant)(Succ(Succ(rn f(s 1))))
   (rn f t)(rn f rhs)(rn f d)g h(rn f i)(rn f j)).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ms).
 - exact obs1.
 - exact sd.
 - exact left.
 - exact right.
 - exact route.
 - exact(and_left _ _ _ child).
Qed.
Lemma body_track G p s r d old F A t head fee lhs rhs B origin oldhead oldfee l0 grant
 (fr:frame G p old s d r F)(mt:derives G(Eq(r 3)(lam A t)))(ml:derives G(Eq(r 11)(bind head fee lhs rhs)))
 (parent:track G p(Succ(s 1))(lam B origin)(bind oldhead oldfee l0 grant)(Succ(s 1))(r 3)(r 11)):
 track G p(Succ(Succ(s 1)))origin grant(Succ(Succ(s 1)))t rhs.
Proof.
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(row0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ view))).
 destruct parent as [[src0 dst0]route].
 pose(found:=ArithmeticDevelopedBinderAlignment.at_lambda G p(Succ(s 1))B origin oldhead oldfee l0 grant(Succ(s 1))(r 3)(r 11)A t head fee lhs rhs bk src0 dst0 route mt ml).
 destruct src0 as [[nb tb]lb].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G ArithmeticBinaryConstructors.LamNode B origin _ tb)as [_ zfit].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G ArithmeticBinaryConstructors.LamNode oldhead oldfee l0 grant _ lb)as [[[_ _]_]gfit].
 assert(actual:derives G(And(Le(Succ(Succ(s 1)))(ArithmeticUniformStampObservers.rank_size p))
   (And(Le t(ArithmeticUniformStampObservers.rank_size p))(Le rhs(ArithmeticUniformStampObservers.rank_size p))))).
 {eapply(ArithmeticDevelopedEnclosingRetainedLift.child_row G p d(Succ(s 1))(r 3)(r 11)(r 13)(r 16)A t head fee lhs rhs _ bk row0 mt ml).
  intros K f g h more child;cbn[rename_formula];rewrite ArithmeticUniformStampObservers.rank_ren.
  pose(v:=fun i=>ArithmeticRankedCompactRows.field K(pars(ren f p))(rn f d)(Succ(Succ(rn f(s 1))))(rn f t)(rn f rhs)g h i(and_left _ _ _ child)).
  apply and_intro;[exact(v 1)|apply and_intro;[exact(v 2)|exact(v 3)]]. }
 pose(depth:=and_left _ _ _ actual);pose(end_t:=and_left _ _ _ (and_right _ _ _ actual));pose(end_l:=and_right _ _ _ (and_right _ _ _ actual)).
 split;[split;[exact(depth,zfit,gfit)|exact(depth,end_t,end_l)]|].
 eapply or_elim;[exact(and_right _ _ _ found)| |apply here].
 eapply ArithmeticDevelopedBinderAlignment.dest;[apply here|apply ArithmeticFusedPathClosure.identity;apply ArithmeticDevelopedQueryPath.bounded_code;apply under;assumption].
Qed.
Section Chain.
Context {G p s r d old F cp mark flag A t head fee lhs rhs fp}
 (next:firing G fp)(q:=obs next)(sr:=input next)(rr:=output next)
 {M d1 v x y l1 r1 h1 j1}
 (previous:frame G p old s d r F)(alignment:derives G(aligned s r))(paid:derives G(cert(worker p s r d)cp mark flag))
 (first_post:derives G(post p s r d mark flag))
 (term0:derives G(Eq(r 3)(lam A t)))(mark0:derives G(Eq(r 11)(bind head fee lhs rhs)))
 (into_term:derives G(Eq(r 9)(source binder v)))(into_mark:derives G(Eq mark(stamp binder v)))
 (children:derives G(results(deco M)q d1 binder v x y l1 r1 h1 j1))
 (out_term:derives G(Eq(lam x y)(lam(rr 2)(rr 3))))(out_mark:derives G(Eq(bind(v 11)(v 10)l1 r1)(rr 4)))
 (second_post:derives G(post q sr rr(price next)(label next)(ArithmeticFusedOccurrenceCopyFlow.flag G fp next))).
Theorem at_next S N i j (ms:derives G(rank S))(before:derives G(reading S N t rhs i j)):
 derives G(reading(pars q)(sr 1)(rr 9)(label next)i j).
Proof.
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ previous).
 pose(fr:=ArithmeticFusedOccurrenceCopyFlow.frame next).
 pose(bq:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(first0:=ArithmeticDevelopedEnclosingRetainedLift.at_firing G p s r d old F cp mark flag A t head fee lhs rhs
  (v 2)(v 3)(v 11)(v 10)(v 4)(v 5)S N i j previous alignment paid first_post term0 mark0 into_term into_mark ms before).
 pose(second:=at_sweep G(pars p)(Succ(s 1))M q d1 v x y l1 r1 h1 j1 i j ltac:(field bk)bq first0 children).
 pose(returned:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(eq0:=transitivity _ _ _ _ out_mark(and_left _ _ _ returned)).
 pose(body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ out_term).
 pose(tag:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ eq0)).
 pose(right:=ArithmeticFusedOccurrenceCopyInterfaceUse.point G(pars q)(Succ(v 1))y r1(rr 3)(rr 11)i j
   (symmetry _ _ _ body)(symmetry _ _ _ tag)second).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.at_copy G fp(pars q)next(Succ(v 1))i j ltac:(field bq)right second_post).
Qed.
Theorem at_origin X n origin grant i j
 (ms:derives G(rank(src X)))(start:derives G(seed(src X)n origin grant i j))
 (path:track G p n origin grant(Succ(Succ(s 1)))t rhs):
 derives G(reading(pars q)(sr 1)(rr 9)(label next)i j).
Proof.
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ previous).
 exact(at_next(pars p)(Succ(Succ(s 1)))i j ltac:(field bk)
  (at_input G X p s r d old F A t head fee lhs rhs n origin grant i j previous term0 mark0 ms start path)).
Qed.
Theorem at_callee X B origin oldhead oldfee l0 grant i j
 (ms:derives G(rank(src X)))(start:derives G(seed(src X)(Succ(Succ(s 1)))origin grant i j))
 (parent:track G p(Succ(s 1))(lam B origin)(bind oldhead oldfee l0 grant)(Succ(s 1))(r 3)(r 11)):
 derives G(reading(pars q)(sr 1)(rr 9)(label next)i j).
Proof.
 exact(at_origin X(Succ(Succ(s 1)))origin grant i j ms start
  (body_track G p s r d old F A t head fee lhs rhs B origin oldhead oldfee l0 grant previous term0 mark0 parent)).
Qed.
End Chain.
End ArithmeticDevelopedEnclosingRetainedChain.
Print Assumptions ArithmeticDevelopedEnclosingRetainedChain.at_sweep.
Print Assumptions ArithmeticDevelopedEnclosingRetainedChain.at_next.
Print Assumptions ArithmeticDevelopedEnclosingRetainedChain.at_input.
Print Assumptions ArithmeticDevelopedEnclosingRetainedChain.at_origin.
Print Assumptions ArithmeticDevelopedEnclosingRetainedChain.at_callee.
