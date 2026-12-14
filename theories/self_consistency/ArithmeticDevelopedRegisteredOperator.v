(** Recover the whole signed operator at the first selected physical firing.
    The enclosing application only supplies the final observation and its suffix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticAdditionCancellation
 ArithmeticMaximumFunctionality ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticSelectedStampWitness
 ArithmeticOffsetSubstitutionSetup ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyTree
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPathStart
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSelectedContractum
 ArithmeticDevelopedRootCallee ArithmeticDevelopedRootOperand ArithmeticDevelopedRootFiring ArithmeticDevelopedRootReturn
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedFiringAfterOffsets ArithmeticDevelopedFiringDecrease ArithmeticDevelopedFiringOrigin
 ArithmeticDevelopedFirstSelectedBeta ArithmeticDevelopedUnchangedDepth ArithmeticDevelopedPathInvariant
 ArithmeticUniformStampObservers ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticFusedOccurrenceCopyHead
 ArithmeticOccurrenceRouteAlternatives ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredBeta ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedOperandLookup ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticDevelopedFilteredDeadline ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedSelectedOrigins
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformContractumSupply ArithmeticUniformSweepBeta ArithmeticRankedRedexProgram.
Module ArithmeticDevelopedRegisteredOperator.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation hist:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation pi:=(binary TPi).
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation formed:=ArithmeticDevelopedRootCallee.declaration.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation lam:=(binary TLam).

Definition operator X Z n D F V label:=And(chart X Z)(node X Z n D F V label).
Lemma operator_ren X Z n D F V label f:
 rename_formula f(operator X Z n D F V label)=operator(rx f X)(rn f Z)(rn f n)(rn f D)(rn f F)(rn f V)(rn f label).
Proof. unfold operator;cbn[rename_formula];rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren,ArithmeticFusedSelectedTypedMark.row_ren;reflexivity. Qed.

Theorem at_path G X Z P w Q U D V T oh th p N E k c n uf l m F L
 (gr:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(pos X P w N E k c n uf))
 (src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(hist p(key n uf l)(key m F L)))
 (place:derives G(Eq m(w 3)))(initial:derives G(Eq l(w 6))):
 derives G(operator X Z m D F V L).
Proof.
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by(field gr).
 pose(term0:=ArithmeticDevelopedRootCallee.returned G X P w N E k c n uf l p m F L(and_left _ _ _ fund)loc place src dst route).
 pose(mark:=transitivity _ _ _ _ (ArithmeticDevelopedOffsetInduction.same_label G p n uf l m F L src dst route)initial).
 assert(signed:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(field gr).
 apply and_intro;[field gr|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ signed)];
 repeat first[split|exact tt|apply eq_reflexivity|exact(symmetry _ _ _ place)|exact(symmetry _ _ _ (and_right _ _ _ term0))|exact(symmetry _ _ _ mark)].
Qed.

Lemma at_literal G X Z n D F V L A t B
 (source:derives G(operator X Z n D F V L))(literal:derives G(Eq F(lam A t)))(product:derives G(Eq V(pi A B))):
 derives G(operator X Z n D(lam A t)(pi A B)L).
Proof.
 apply and_intro;[exact(and_left _ _ _ source)|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ source)];repeat first[split|exact tt|apply eq_reflexivity|assumption].
Qed.
Lemma at_run G X Z n D F V L arg b i q y a s B
 (source:derives G(operator X Z n D F V L))(fired:derives G(run(fields q arg b i)F L n y a s))
 (product:derives G(Eq V(pi(s 2)B))):
 derives G(operator X Z n D(lam(s 2)(s 3))(pi(s 2)B)L).
Proof. exact(at_literal G X Z n D F V L(s 2)(s 3)B source(and_left _ _ _ fired)product). Qed.

Definition observation G X Z n D M q m D0 V F L arg b y a i j target:=
 ArithmeticDevelopedRootFiring.observed_with
  (fun K f g s B tail=>derives K(ArithmeticDevelopedRootFiring.original_child X Z n D f g s B)->
   derives K(operator(rx g(rx f X))(rn g(rn f Z))(rn g(rn f n))(rn g(rn f D))
    (lam(rn g(s 2))(rn g(s 3)))(pi(rn g(s 2))B)(rn g(rn f L)))->tail)
  formed G M q m D0 V F L arg b y a i j target.
Local Abbreviation keep:=(fun (_:list formula)(_ _ _ _ _ _:term)(A:Type)=>A).
Local Abbreviation expose:=(ArithmeticDevelopedRootReturn.exposure_using keep observation).

Theorem at_contractum G X Z P w Q U D V T oh th p N E k c n uf l m F L fn x C o q arg b y a M target
 (gr:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(pos X P w N E k c n uf))
 (or0:derives G(ArithmeticOriginalApplicationOccurrences.origin X N E fn x C o))(selected:derives G(ArithmeticFusedOccurrenceCopyChoice.picked(ArithmeticFusedSelectedQuerySource.box w)c fn))
 (src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(hist p(key n uf l)(key m F L)))
 (real:derives G(ArithmeticDevelopedSelectedContractum.contractum q m F arg L b y a(o 3)))(at0:derives G(Eq m(w 3)))(inside:derives G(inc(obs X)M))
 (initial:derives G(Eq l(w 6)))
 (go:observation G X Z m D M q m D V F L arg b y a(o 3)(o 5)target):derives G target.
Proof.
 pose(packet:=at_path G X Z P w Q U D V T oh th p N E k c n uf l m F L gr loc src dst route at0 initial).
 eapply(ArithmeticDevelopedRootFiring.at_marked_contractum G X Z P w Q U D V T oh th p N E k c n uf l m F L fn x C o q arg b y a M target
  gr loc or0 selected src dst route real at0 inside).
 intros W z fields0 next fit run0 V1 g B ca cb step prod body entry.
 eapply(go W z fields0 next fit run0 V1 g B ca cb step prod body).
 - eapply imp_elim;[exact entry|exact(step _ (next _ initial))].
 - pose proof(next _ packet)as first;rewrite operator_ren in first.
   pose proof(step _ first)as final;rewrite operator_ren in final.
   pose proof(step _ (and_left _ _ _ run0))as literal;cbn[rename_formula]in literal;rewrite ArithmeticBinaryConstructors.binary_rename in literal.
   exact(at_literal _ _ _ _ _ _ _ _ _ _ _ final literal prod).
Qed.

Theorem at_prefix G X Z P w Q U D V T oh th p s pass m M target(gr:derives G(grant X Z P w Q U D V T oh th))
 (loc:derives G(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(at0:derives G(Eq m(w 3)))(inside:derives G(inc(obs X)M))
 (go:ArithmeticDevelopedRootFiring.selected_using keep observation G X Z w p s pass m D V M target):ArithmeticDevelopedFiringAfterOffsets.signed_callback G X Z w p s pass m target.
Proof.
 intros K f fn x C o uf ux bl br ext orig0 picked et el grades form cut operand J h F arg L b y a more src dst asrc adst left right real.
 pose proof(ext _ loc)as l0;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in l0.
 pose(ln:=ArithmeticDevelopedRootFiring.same_operand K(rx f X)(rp f P)(rr f w)(rn f(s 0))(rn f(s 1))(rn f(s 2))(rn f(s 3))(rn f(s 4))(rn f(s 5))uf et l0).
 pose proof(ext _ gr)as g0;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in g0.
 pose proof(ext _ inside)as in0;rewrite ArithmeticTypedSourceTransfer.includes_rename in in0.
 pose proof(more _ g0)as gr1;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in gr1.
 pose proof(more _ l0)as loc1;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in loc1.
 pose proof(more _ orig0)as old1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in old1.
 pose proof(more _ operand)as child;rewrite ArithmeticDevelopedFiringAfterOffsets.operand_ren in child.
 pose(X1:=rx h(rx f X));pose(w1:=rr h(rr f w));pose(s1:=rr h(rr f s)).
 assert(paid:derives J(ArithmeticFusedSelectedPathStart.funded X1(rp h(rp f P))w1))by(field gr1).
 pose(input:=ArithmeticDevelopedRootOperand.at_prefix J X1(rp h(rp f P))w1(rr h(rr f p))s1(rn h fn)(rn h x)(rn h C)(rr h o)(rn h ux)(rn h br)
 (rn h(rn f m))arg b ltac:(field gr1)(and_left _ _ _ paid)loc1(more _ (ext _ at0))old1(and_right _ _ _ child)asrc adst right).
 pose proof(more _ ln)as anchor;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in anchor.
 eapply(at_contractum J(rx h(rx f X))(rn h(rn f Z))(rp h(rp f P))(rr h(rr f w))(rn h(rn f Q))(rn h(rn f U))(rn h(rn f D))(rn h(rn f V))(rn h(rn f T))
 (rn h(rn f oh))(rn h(rn f th))(rr h(rr f p))(rn h(rn f(s 0)))(rn h(rn f(s 1)))(rn h(rn f(s 2)))(rn h(rn f(s 3)))(rn h(rn f(s 4)))
 (rn h uf)(rn h bl)(rn h(rn f m))F L(rn h fn)(rn h x)(rn h C)(rr h o)(rr h(rr f pass))arg b y a(rename_parameters h(rename_parameters f M))_);
 [exact gr1|exact anchor|exact old1|lift more picked ArithmeticFusedOccurrenceCopyChoice.picked_ren|exact src|exact dst|exact left|exact real|
 exact(more _ (ext _ at0))|lift more in0 ArithmeticTypedSourceTransfer.includes_rename|exact(more _ el)| ].
 exact(go K f fn x C o uf ux bl br ext orig0 picked et el grades form cut J h F arg L b y a more left right dst input).
Qed.
Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point.
Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Theorem at_origin G X Z P w Q U D V T oh th p q s n t l u a i j M A(small:bounded A)
 (gr:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (machine:derives G(bank p))(r:derives G(ready p q))(last:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (root:derives G(Le n(w 3)))(inside:derives G(inc(obs X)M))(go:expose G X Z w D V p s n t l u a M A):derives G A.
Proof.
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))).
 pose(loc:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ data))).
 pose(limits:=and_left _ _ _ (and_right _ _ _ hit)).
 assert(src:bounds G p(s 4)(s 8)(s 9))by(repeat split;first[exact(and_left _ _ _ limits)|exact(and_left _ _ _ (and_right _ _ _ limits))|exact(and_right _ _ _ (and_right _ _ _ limits))]).
 eapply(ArithmeticDevelopedFirstSelectedBeta.ordered_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small gr hit machine r last b app0 non lam).
 intros J f N F L Y B more dst route firing age trail.
 pose proof(more _ loc)as loc1;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in loc1.
 pose(dep:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ loc1))).
 pose(order:=and_left _ _ _ (ArithmeticDevelopedUnchangedDepth.along J(rr f p)(rn f(s 4))(rn f(s 8))(rn f(s 9))N F L
 (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more src)dst route)).
 assert(bottom:derives J(Le(rn f(w 3))(rn f(s 4))))by(eapply right_equality;[exact(symmetry _ _ _ dep)|apply ArithmeticAdditionCancellation.extend_right]).
 pose(same:=ArithmeticMaximumFunctionality.antisymmetric _ _ _ (transitive _ _ _ _ age(more _ root))(transitive _ _ _ _ bottom order)).
 eapply(at_prefix J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f p)(rr f s)(ArithmeticLiftedPassStorage.fields(rr f p))N(rename_parameters f M)_);
 [lift more gr ArithmeticDevelopedFiringDecrease.facts_ren|exact loc1|exact same|lift more inside ArithmeticTypedSourceTransfer.includes_rename|
 exact(go J f N F L Y B more same route firing trail)].
Qed.
Local Abbreviation st:=subst_term. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Definition registered G X Z P w D V p n t l u a i j M A:=forall J f s,mv G J f->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 expose J(rx f X)(rn f Z)(rr f w)(rn f D)(rn f V)(rr f p)s(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rename_parameters f M)(rename_formula f A).
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation asked:=(ArithmeticDevelopedFilteredDeadline.grant seed).
Local Abbreviation seen:=(ArithmeticFusedOccurrenceCopyDeep.observed ArithmeticFusedSelectedOrigins.motive(fixed asked)).
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Definition prepare G X Z P w Q U D V T oh th p q n t l u a i j M A(small:bounded A)
 (root:derives G(Le n(w 3)))(inside:derives G(inc(obs X)M))(go:registered G X Z P w D V p n t l u a i j M A):
 ArithmeticDevelopedRegisteredBeta.prepared G X Z P w Q U D V T oh th p q n t l u a i j A.
Proof.
 intros J f s more _ gr hit mac r _ edge0 b app0 non lam.
 eapply(at_origin J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f p)(rr f q)s
 (rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rn f i)(rn f j)(rename_parameters f M)(rename_formula f A));
 [apply ArithmeticInductionSyntax.rename_bounded;exact small|exact gr|exact hit|exact mac|exact r|exact edge0|exact b|exact app0|exact non|exact lam|
 exact(more _ root)|lift more inside ArithmeticTypedSourceTransfer.includes_rename|exact(go J f s more hit)].
Qed.
Theorem at_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j M A(small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedSourcePolicy.permission_for true X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(call:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(root:derives G(Le(s 1)(st z(w 3))))(inside:derives G(inc(obs(sx z X))M))
 (go:registered G(sx z X)(st z Z)(sp z P)(ss z w)(st z D)(st z V)p(s 1)(app s)(label s)(r 9)a i j M A):derives G A.
Proof.
 eapply(ArithmeticDevelopedRegisteredBeta.prepare_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A small allow S E call F cp N lambda ask).
 eapply prepare;[exact small|exact root|exact inside|exact go].
Qed.
End ArithmeticDevelopedRegisteredOperator.
Print Assumptions ArithmeticDevelopedRegisteredOperator.at_path.
Print Assumptions ArithmeticDevelopedRegisteredOperator.at_run.
Print Assumptions ArithmeticDevelopedRegisteredOperator.at_contractum.
Print Assumptions ArithmeticDevelopedRegisteredOperator.at_prefix.
Print Assumptions ArithmeticDevelopedRegisteredOperator.at_origin.
Print Assumptions ArithmeticDevelopedRegisteredOperator.at_site.
