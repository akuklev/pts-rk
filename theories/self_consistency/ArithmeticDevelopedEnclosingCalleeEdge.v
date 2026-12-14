(** At two adjacent beta nodes the inner physical result is the value
    returned by the parent's left child. Recover both the term and its
    mark from the two independently observed passes on the same input. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticLiftedPassBeta ArithmeticLiftedPassAgreementEffects
 ArithmeticLiftedPassFunctionality ArithmeticLiftedPassConstructors ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticDevelopedRegisteredBeta ArithmeticDevelopedPhysicalCopyRules ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticRankedOccurrenceInduction ArithmeticOffsetSubstitutionSetup ArithmeticUniformContractumSupply ArithmeticOccurrenceCopyCarrier ArithmeticStampCopySupply ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyTransport
 ArithmeticFusedOccurrenceCopyInterface ArithmeticDevelopedEnclosingRetainedLift
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticBinaryConstructors ArithmeticDevelopedEnclosingRetainedChain ArithmeticDevelopedEnclosingRetainedPrices ArithmeticAdditionCancellation
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDevelopedOffsetInduction ArithmeticDevelopedBinderAlignment ArithmeticFusedOccurrenceCopyPositionTrack
 ArithmeticFusedPathClosure ArithmeticDevelopedQueryPath ArithmeticRankedCompactRows ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticTypingRowDescent ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedCertifiedShift ArithmeticDevelopedLowerSortReturn ArithmeticFusedSymbolicOffsetRoot
 ArithmeticDevelopedCompactPackage ArithmeticCapturedBinderRows ArithmeticTypedSourceTransfer ArithmeticRankedLookupInterfaces
 ArithmeticSelectedLambdaComparison ArithmeticDevelopedOffsetLambda ArithmeticDevelopedRegisteredChildren.
Module ArithmeticDevelopedEnclosingCalleeEdge.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.ProjectField.
Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation decorate:=ArithmeticLiftedPassInvariant.decorate.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation group:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation marked:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation tables:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].
Local Definition comparison (p q:nat->term) i:=match i with
 |0=>p 0|1=>p 1|2=>p 2|3=>p 3|4=>p 4|5=>p 5|S(S(S(S(S(S j)))))=>q j end.
Record physical G:=Physical {
 obs:nat->term; family:nat->term; before:nat->term; after:nat->term; price:term; old:bool;
 layout:ArithmeticOffsetSubstitutionSetup.parameters; motive:ArithmeticRankedOccurrenceInduction.motive;
 graph:term; label:term; flag:term;
 site:ArithmeticUniformSweepSite.site G(decorate motive)obs family price(ArithmeticRankedRedexProgram.Application old)before(after 9);
 links:derives G(ArithmeticUniformSweepProvenance.call_edges family old before after);
 sons:derives G(call(decorate motive)obs price old before after);
 frame:ArithmeticUniformSweepBetaSource.frame G obs old before price after layout;
 aligned:derives G(ArithmeticUniformSweepBetaSource.align before after);
 signed:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker obs before after price)graph label flag);
 result:derives G(post obs before after price label flag)
}.
Arguments obs {_} _. Arguments family {_} _. Arguments before {_} _. Arguments after {_} _.
Arguments price {_} _. Arguments old {_} _. Arguments layout {_} _. Arguments graph {_} _.
Arguments label {_} _. Arguments flag {_} _. Arguments site {_} _. Arguments links {_} _.
Arguments sons {_} _. Arguments frame {_} _. Arguments aligned {_} _. Arguments signed {_} _. Arguments result {_} _.

Definition registered {G X Z P w K Y a D I U V C oh th F T R b cost ctrl p q d kind s r F0 cp mark hf Q Pol}
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y a D I U V C oh th F T R b cost ctrl p q d kind s r F0 cp mark hf Q Pol):physical G.
Proof.
 refine(Physical G p q s r d kind F0
 (ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate Pol)Q)Q))
 cp mark hf _ _ _ _ _ _ _);destruct event;assumption.
Defined.

Lemma observers G (F:physical G):derives G(valid(tables(obs F))).
Proof.
 pose(store:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled(site F))).
 apply and_intro;[field store|apply and_intro].
 - exact(ArithmeticDevelopedRegisteredBeta.raw_table G(obs F)(family F)store(and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0(site F))))).
 - field store.
Qed.
Lemma recorded G (F:physical G):
 derives G(seen(tables(obs F))(before F 1)(group(before F))(marked(before F))(after F 9)(label F)).
Proof.
 pose(store:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled(site F))).
 pose(cs:=ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ (sons F)).
 exact(ArithmeticLiftedPassBeta.install_beta G(obs F)(family F)(old F)(before F)(price F)(after F)(layout F)(graph F)(label F)(flag F)store
 (links F)(frame F)(signed F)(result F)(ArithmeticUniformSweepSite.parent(site F))(and_left _ _ _ cs)(and_right _ _ _ cs)).
Qed.
Lemma contract G (F:physical G) S N i j (ms:derives G(rank S))(rd:derives G(reading S N(after F 3)(after F 11)i j)):
 derives G(reading(pars(obs F))(before F 1)(after F 9)(label F)i j).
Proof.
 pose(p:=obs F);pose(s:=before F);pose(r:=after F);pose(d:=price F);pose(fr:=frame F).
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(box:=ArithmeticOccurrenceCopyCarrier.fields(r 0)(r 1)(ArithmeticStampCopySupply.copy_cap(ArithmeticUniformSweepBetaSource.worker p s r d))(graph F)).
 pose(rt:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 eapply(ArithmeticFusedOccurrenceCopyTransport.copy G S p p box(s 1)(r 6)(r 7)(s 7)(r 8)N d(r 3)(r 11)i j Zero(Succ(s 1))(s 1)(r 9)(label F)d(s 10)(flag F)).
 - exact ms.
 - exact bk.
 - exact bk.
 - apply and_intro;[exact(ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ fr)|exact(and_left _ _ _ (signed F))].
 - exact rd.
 - exact(and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ fr)).
 - exact(ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ fr).
 - apply and_intro;[exact(ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ fr)|exact(and_left _ _ _ (and_right _ _ _ (signed F)))].
 - pose(ag:=and_left _ _ _ (aligned F));eapply ArithmeticFactTransport.transport;[|eapply and_left;do 3 eapply and_right;exact rt];eqs.
 - exact(and_left _ _ _ (result F)).
Qed.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Definition depth_motive:=ArithmeticRankedOccurrenceInduction.Motive
 (fun _ _ n _ _ start _=>Le start n)(fun _ _ _ _ _ _ _=>bounded_le _ _)
 (fun _ _ _ _ _ _ _ _ _=>eq_refl)(fun _ _ _ _ _ _ _ _=>eq_refl)(fun _ _ _ _ _ _ _ _=>eq_refl).
Lemma along_depth G p n t l m u a (route:track G p n t l m u a):derives G(Le n m).
Proof.
 destruct route as [[src0 dst0]way].
 eapply(ArithmeticDevelopedOffsetInduction.along G depth_motive p n Zero n t l m u a src0 dst0 way).
 - apply reflexive.
 - intros K f ext J z more slots fits step prev.
   eapply right_equality;[apply symmetry;exact(and_left _ _ _ step)|eapply transitive;[exact prev|apply ArithmeticAdditionCancellation.extend_right]].
Qed.
Section Adjacent.
Context {G}(inner parent:physical G)
 (s:=before inner)(r:=after inner)(u:=before parent)(v:=after parent)

 (dep:derives G(Eq(u 1)(s 1)))(term_at:derives G(Eq(u 2)(group s)))(mark_at:derives G(Eq(u 4)(marked s))).
Theorem at_left:derives G(And(Eq(r 9)(lam(v 2)(v 3)))(Eq(label inner)(v 4))).
Proof.
 pose(cs:=ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ (sons parent)).
 assert(left:derives G(seen(tables(obs parent))(s 1)(group s)(marked s)(lam(v 2)(v 3))(v 4))).
 {eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ cs)];eqs. }
 exact(ArithmeticLiftedPassFunctionality.agree G(comparison(tables(obs inner))(tables(obs parent)))
 (s 1)(group s)(marked s)(r 9)(label inner)(lam(v 2)(v 3))(v 4)
 (and_intro _ _ _ (observers _ inner)(observers _ parent))(recorded G inner)left).
Qed.
Context {A t head fee lhs rhs}
 (source:derives G(Eq(r 3)(lam A t)))(grant:derives G(Eq(r 11)(bind head fee lhs rhs))).
Theorem at_return S N i j (ms:derives G(rank S))(start:derives G(reading S N t rhs i j)):
 derives G(reading(pars(obs parent))(u 1)(v 9)(label parent)i j).
Proof.
 pose(fr:=frame inner);pose(next:=frame parent).
 pose(eq0:=at_left).
 pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(header:=and_left _ _ _ (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ next)).
 pose(body:=ArithmeticDevelopedEnclosingRetainedLift.at_firing G(obs inner)s r(price inner)(old inner)
 (layout inner)(graph inner)(label inner)(flag inner)
 A t head fee lhs rhs(v 2)(v 3)(u 6)(v 14)(v 10)(v 11)S N i j fr (aligned inner)
 (signed inner)(result inner) source grant (and_left _ _ _ eq0)
 (transitivity _ _ _ _ (and_right _ _ _ eq0)header)ms start).
 exact(contract G parent(pars(obs inner))(Succ(s 1))i j ltac:(field bk)body).
Qed.
Theorem at_callee X n B origin original_head original_fee left original_mark i j
 (src:=ArithmeticSelectedLambdaComparison.source X)(ms:derives G(rank src))
 (paid:derives G(ArithmeticDevelopedOffsetLambda.certified src(Succ n)origin original_mark i j))
 (path:track G(obs inner)n(lam B origin)(bind original_head original_fee left original_mark)(Succ(s 1))(r 3)(r 11)):
 derives G(reading(pars(obs parent))(u 1)(v 9)(label parent)i j).
Proof.
 pose(fr:=frame inner);pose(p:=obs inner);pose(bk:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(order:=along_depth _ _ _ _ _ _ _ _ path).
 destruct path as [[src0 dst0]route].
 pose(split0:=ArithmeticDevelopedBinderAlignment.at_lambda G p n B origin original_head original_fee left original_mark(Succ(s 1))(r 3)(r 11)
 A t head fee lhs rhs bk src0 dst0 route source grant).
 destruct src0 as [[nb tb]lb].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.raw_parts G ArithmeticBinaryConstructors.LamNode B origin _ tb)as [_ zfit].
 destruct(ArithmeticFusedOccurrenceCopyPositionTrack.fields G ArithmeticBinaryConstructors.LamNode original_head original_fee left original_mark _ lb)as [[[_ _]_]gfit].
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(row0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ view))).
 assert(actual:derives G(And(Le(Succ(Succ(s 1)))(ArithmeticUniformStampObservers.rank_size p))
   (And(Le t(ArithmeticUniformStampObservers.rank_size p))(Le rhs(ArithmeticUniformStampObservers.rank_size p))))).
 {eapply(ArithmeticDevelopedEnclosingRetainedLift.child_row G p(price inner)(Succ(s 1))(r 3)(r 11)(r 13)(r 16)A t head fee lhs rhs _ bk row0 source grant).
  intros K f g h more child;cbn[rename_formula];rewrite ArithmeticUniformStampObservers.rank_ren.
  pose(vv:=fun idx=>ArithmeticRankedCompactRows.field K(pars(ArithmeticSuperdevelopmentSubstitutionInduction.ren f p))(rename_term f(price inner))
    (Succ(Succ(rename_term f(s 1))))(rename_term f t)(rename_term f rhs)g h idx(and_left _ _ _ child)).
  apply and_intro;[exact(vv 1)|apply and_intro;[exact(vv 2)|exact(vv 3)]]. }
 pose(depth:=and_left _ _ _ actual);pose(end_t:=and_left _ _ _ (and_right _ _ _ actual));pose(end_l:=and_right _ _ _ (and_right _ _ _ actual)).
 pose(fits:=transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ order)depth).
 assert(childpath:track G p(Succ n)origin original_mark(Succ(Succ(s 1)))t rhs).
 {split;[split;[exact(fits,zfit,gfit)|exact(depth,end_t,end_l)]|].
  eapply or_elim;[exact(and_right _ _ _ split0)| |apply here].
  eapply ArithmeticDevelopedBinderAlignment.dest;[apply here|apply ArithmeticFusedPathClosure.identity;apply ArithmeticDevelopedQueryPath.bounded_code;apply under;assumption]. }
 eapply(at_return(pars p)(Succ(Succ(s 1)))i j ltac:(field bk)).
 exact(ArithmeticDevelopedEnclosingRetainedChain.at_input G X p s r(price inner)(old inner)(layout inner)A t head fee lhs rhs
   (Succ n)origin original_mark i j fr source grant ms paid childpath).
Qed.

Theorem at_prices X Z K F T R budget room ctrl n k E D fn x W o U B B1 z hd cost l0 mark0 parent_grade raw script L H Y ca i cb j
 (Q:=ArithmeticSelectedStampWitness.obs X)(M:=ArithmeticFusedSymbolicOffsetRoot.target F T R)(z0:=lam B1 z)(arg:=lam B z0)
 (resources:ArithmeticFusedPathDeclarationProductRanks.resources G Q K M F T R budget room ctrl)
 (stamp_paid:derives G(ArithmeticFusedOperandStamp.row Q K M F room ctrl(ArithmeticTypingRowDescent.carrier Q)))
 (place:derives G(ArithmeticFusedOperandScene.scene Q F room ctrl n k E D arg))
 (caller:derives G(ArithmeticOriginalApplicationOccurrences.origin X(Succ n)E fn x W o))
 (signed0:derives G(ArithmeticDevelopedRegisteredOperator.operator X Z n D arg U(bind hd cost l0 mark0)))
 (shift:derives G(ArithmeticDevelopedCertifiedShift.witnessed k U(binary TPi(o 0)(o 1))))
 (cash:derives G(ArithmeticDevelopedCompactPackage.funded room K))(ih:ArithmeticDevelopedLowerSortReturn.witness G M parent_grade)
 (low:derives G(Le(Succ(o 3))parent_grade))(ms:derives G(rank(ArithmeticSelectedLambdaComparison.source X)))
 (request:derives G(ArithmeticCapturedBinderRows.row K n k arg W raw script(binary TPi L H)))(model:derives G(ArithmeticTypedSourceTransfer.models Y))
 (asked:derives G(ArithmeticRankedLookupInterfaces.grades Y n D L H ca i cb j))
 (path:track G(obs inner)n arg(bind hd cost l0 mark0)(Succ(s 1))(r 3)(r 11)):
 derives G(reading(pars(obs parent))(u 1)(v 9)(label parent)i j).
Proof.
 pose(seed:=@ArithmeticDevelopedEnclosingRetainedPrices.at_normalized G X Z K F T R budget room ctrl n k E D fn x W o U B B1 z hd cost l0 mark0 parent_grade
   resources stamp_paid place caller signed0 shift cash ih low ms raw script L H Y ca i cb j request model asked).
 exact(at_callee X n B z0 hd cost l0 mark0 i j ms seed path).
Qed.
End Adjacent.
End ArithmeticDevelopedEnclosingCalleeEdge.
Print Assumptions ArithmeticDevelopedEnclosingCalleeEdge.registered.
Print Assumptions ArithmeticDevelopedEnclosingCalleeEdge.at_left.
Print Assumptions ArithmeticDevelopedEnclosingCalleeEdge.at_return.
Print Assumptions ArithmeticDevelopedEnclosingCalleeEdge.at_callee.
Print Assumptions ArithmeticDevelopedEnclosingCalleeEdge.at_prices.
