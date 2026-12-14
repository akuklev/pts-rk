(** At the registered signed occurrence, purchase the caller's product path
    for the exact subsequent operand, restored codomain and physical firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticMaximumFunctionality ArithmeticInductionSyntax ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticFusedSelectedIndexedPosition
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedSelectedQueryPolicy
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup ArithmeticDevelopedRegisteredBeta ArithmeticDevelopedRootFiring
 ArithmeticDevelopedFirstSelectedBeta ArithmeticDevelopedFirstFiring ArithmeticDevelopedUnchangedDepth ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetContractum
 ArithmeticDevelopedPathInvariant ArithmeticDevelopedFiringOrigin ArithmeticDevelopedFiringDecrease ArithmeticDevelopedSourcePolicy ArithmeticUniformStampObservers
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticRankedRedexProgram
 ArithmeticFusedSelectedOrigins ArithmeticDevelopedFilteredDeadline ArithmeticFusedOccurrenceCopyDeep
 ArithmeticTypedModelSyntax ArithmeticGreedyClassifierGrades ArithmeticDevelopedRootReturn ArithmeticTermTowerBounds ArithmeticDevelopedBodyBudget ArithmeticDevelopedComponentChecker ArithmeticFusedRetainedCalleeFormation ArithmeticDevelopedRootCallee ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticDevelopedHistoryDepth ArithmeticDevelopedDeclarationGate ArithmeticDevelopedDeclarationPolicy ArithmeticDevelopedCertifiedShift ArithmeticDevelopedRegisteredDomain ArithmeticDevelopedRootChecker ArithmeticDevelopedSourceChecks ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedQuerySource ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyChoice.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRegisteredTyping ArithmeticDevelopedRestoredRead ArithmeticDevelopedRootDomainReturn ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceStageSelection ArithmeticDevelopedRootReadReturn ArithmeticDevelopedRootProductHistory ArithmeticDevelopedRootOperand ArithmeticDevelopedSelectedContractum ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticParallelPassObservation ArithmeticSelectedStampLeaves ArithmeticDevelopedCallerFormation ArithmeticTypedProductGrades.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerReturnFormation ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedReturnGradeInduction.
Module ArithmeticDevelopedRootProductSite.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation hist:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bounds:=ArithmeticDevelopedPathInvariant.bounds. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation edge:=ArithmeticLiftedPassRows.edge. Local Abbreviation fields:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation suffix:=ArithmeticDevelopedFirstFiring.suffix.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation bank:=ArithmeticUniformStampObservers.models.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready. Local Abbreviation prep:=ArithmeticDevelopedRegisteredBeta.prepared.
Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation full:=ArithmeticFusedRetainedCalleeFormation.body_fields. Local Abbreviation pi:=(binary TPi).
Local Abbreviation law:=ArithmeticDevelopedDeclarationPolicy.law. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation recovery:=ArithmeticDevelopedRestoredRead.recovery.

Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation cutread:=ArithmeticDevelopedRootReadReturn.read_at.
Local Abbreviation operand:=ArithmeticDevelopedRootOperand.input. Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run.
Local Abbreviation captured:=ArithmeticDevelopedSelectedContractum.fields. Local Abbreviation tabs:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation stamp_observer:=(fun J Y Z n D=>ArithmeticDevelopedRootFiring.stamped Y Z n D full J).
Local Abbreviation wants:=ArithmeticDevelopedRootProductHistory.requested.

Lemma recovery_up G J f n u k V U C (m:mv G J f)(r:recovery G n u k V U C):
 recovery J(rn f n)(rn f u)(rn f k)(rn f V)(rn f U)(rn f C).
Proof.
 intros K g A B Z ext eq0 go. cbn[rename_formula]in eq0;rewrite rename_term_comp in eq0.
 eapply(r K _ A B Z(ArithmeticSourceStageSelection.compose _ _ _ _ _ m ext)eq0).
 intros L h M next mm;pose(out:=go L h M next mm).
 clearbody out;repeat rewrite rename_term_comp in out;repeat rewrite rename_term_comp;exact out.
Qed.
Lemma run_depth G q F L n m y a s (eq0:derives G(Eq n m))(real:derives G(run q F L n y a s)):derives G(run q F L m y a s).
Proof.
 apply and_intro;[exact(and_left _ _ _ real)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ real))|apply and_intro]].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ real)))];repeat first[split|apply eq_reflexivity|exact tt|exact eq0].
 - exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ real))).
Qed.
Definition purchase G X w N E x T(o pass:nat->term) m V:=forall J f F L arg mark y a s B Z,mv G J f->
 derives J(operand(rx f X)(rr f w)(rn f E)(rn f x)(rn f(o 0))(rn f(o 12))arg mark)->
 derives J(run(captured(rr f pass)arg mark(rn f(o 3)))F L(rn f m)y a s)->derives J(Eq(rn f V)(pi(s 2)B))->
 wants J(rx f X)(rr f w)(rn f N)(rn f E)(rn f x)(rn f T)(rr f o)s arg B Z->derives J Z.
Lemma from_source G X w N E fn x T o pass m D V
 (cfg:derives G(conditions(obs X)))(root:derives G(Eq m(w 3)))(depth0:derives G(Eq N(Succ(w 3))))(cut:derives G(Le(w 4)(w 3)))
 (replace:derives G(ty(obs X)(w 3)D(w 5)V))(old:derives G(orig X N E fn x T o))
 (formation:derives G(ArithmeticDevelopedCallerFormation.result(obs X)N E x(o 1)(o 6)(o 7)T(o 5)))
 (mac:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))(r:recovery G(w 3)(w 5)(w 4)V(o 0)(o 1))
 (tq:derives G(tabs pass))(raw0:derives G(ArithmeticCheckerFacts.model(pass 3)(pass 2)(Succ(pass 3)))):purchase G X w N E x T o pass m V.
Proof.
 intros J f F L arg b y a s B Z more operand0 firing classifier go.
 eapply(ArithmeticDevelopedRootProductHistory.at_firing J(rx f X)(rr f w)(rn f N)(rn f E)(rn f fn)(rn f x)(rn f T)(rr f o)(rn f D)(rn f V)B arg b(rr f pass)F L y a(rn f(o 3))s Z).
 - lift more cfg conditions_rename.
 - exact(more _ cut).
 - exact(more _ depth0).
 - lift more replace ArithmeticTypedEnvironmentSyntax.typing_rename.
 - lift more old ArithmeticOriginalApplicationOccurrences.origin_ren.
 - lift more formation ArithmeticDevelopedCallerFormation.result_ren.
 - lift more mac ArithmeticOccurrenceCopyDescent.models_ren.
 - exact operand0.
 - exact(recovery_up _ _ _ _ _ _ _ _ _ more r).
 - exact classifier.
 - pose proof(more _ tq)as table;unfold tabs in table;rewrite ArithmeticLiftedPassProgram.model_ren in table;exact table.
 - lift more raw0 ArithmeticCheckerFacts.model_rename.
 - exact(run_depth _ _ _ _ _ _ _ _ _ (more _ root)firing).
 - exact go.
Qed.
(** At the later firing, the caller chooses the return-induction observers.
    The registered occurrence has already supplied the strict bound, the
    weakening and the two original rows used by the comparison. *)
Definition return_prices G X (w:nat->term) n D x C (o:nat->term) V:=forall J f M N base ann B E Z,mv G J f->
 derives J(conditions M)->derives J(inc M N)->
 derives J(ArithmeticFusedPathDeclarationSquarePrice.bounds(obs(rx f X))base)->
 derives J(ArithmeticFusedPathDeclarationSquarePrice.radius base M)->
 derives J(Eq(rn f V)(pi ann(pi B E)))->derives J(ArithmeticFusedReturnGradeInduction.prior M N(rn f(w 7)))->
 ArithmeticDevelopedCallerReturnFormation.demand J(obs(rx f X))M(rn f n)(rn f D)(rn f x)(rn f C)(rr f o)(rn f(w 4))B E Z->derives J Z.

Lemma price_from_source G X w n D fn x C o V(cfg:derives G(conditions(obs X)))(old:derives G(orig X n D fn x C o))
 (gap:derives G(link(w 4)V(pi(o 0)(o 1))))(rank:derives G(ArithmeticTypedProductGrades.bounds(o 3)(o 5)(w 7)))
 (form:derives G(ArithmeticDevelopedCallerFormation.result(obs X)n D x(o 1)(o 6)(o 7)C(o 5))):
 return_prices G X w n D x C o V.
Proof.
 intros J f M N base ann B E Z more mm mn size paid physical ih go.
 eapply(ArithmeticDevelopedCallerReturnFormation.at_registered J(rx f X)M N base(rn f n)(rn f D)(rn f fn)(rn f x)(rn f C)(rr f o)
 (rn f(w 4))(rn f V)ann B E(rn f(w 7))Z).
 - lift more cfg conditions_rename.
 - exact mm.
 - exact mn.
 - exact size.
 - exact paid.
 - lift more old ArithmeticOriginalApplicationOccurrences.origin_ren.
 - pose proof(more _ gap)as gp;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in gp;exact gp.
 - exact physical.
 - lift more form ArithmeticDevelopedCallerFormation.result_ren.
 - exact ih.
 - apply and_intro;[exact(more _ (and_left _ _ _ rank))|exact(more _ (and_right _ _ _ rank))].
 - exact go.
Qed.

Definition service (with_grades:bool) G X w n E x C o pass m V : Type:=
 let path:=purchase G X w n E x C o pass m V in
 if with_grades then (path * return_prices G X w n E x C o V)%type else path.

Definition selected_for (with_grades:bool) G X Z w p (s pass:nat->term) m D V M target:=forall K f fn x C o uf ux bl br,mv G K f->
 derives K(orig(rx f X)(rn f(s 0))(rn f(s 1))fn x C o)->derives K(pick(box(rr f w))(rn f(s 3))fn)->
 derives K(link(rn f(w 4))(rn f V)(pi(o 0)(o 1)))->recovery K(rn f(w 3))(rn f(w 5))(rn f(w 4))(rn f V)(o 0)(o 1)->
 derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->derives K(ArithmeticTypedProductGrades.bounds(o 3)(o 5)(rn f(w 7)))->
 derives K(ArithmeticDevelopedCallerFormation.result(obs(rx f X))(rn f(s 0))(rn f(s 1))x(o 1)(o 6)(o 7)C(o 5))->derives K(Le(Succ(rn f(s 3)))(rn f(s 0)))->
 service with_grades K(rx f X)(rr f w)(rn f(s 0))(rn f(s 1))x C o(rr f pass)(rn f m)(rn f V)->
 forall J h F arg L b y a,mv K J h->
 derives J(hist(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h uf)(rn h bl))(key(rn h(rn f m))F L))->
 derives J(hist(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h ux)(rn h br))(key(rn h(rn f m))arg b))->
 bounds J(rr h(rr f p))(rn h(rn f m))F L->
 derives J(ArithmeticDevelopedRootOperand.input(rx h(rx f X))(rr h(rr f w))(rn h(rn f(s 1)))(rn h x)(rn h(o 0))(rn h(o 12))arg b)->
 stamp_observer J(rx h(rx f X))(rn h(rn f Z))(rn h(rn f m))(rn h(rn f D))(rename_parameters h(rename_parameters f M))(rr h(rr f pass))(rn h(rn f m))(rn h(rn f D))(rn h(rn f V))F L arg b y a(rn h(o 3))(rn h(o 5))(rename_formula h(rename_formula f target)).

Definition selected:=selected_for false.

Lemma at_selected_for with_grades G X Z w p s pass m D V M A
 (cfg:derives G(conditions(obs X)))(replace:derives G(ty(obs X)(w 3)D(w 5)V))(mac:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))
 (address:derives G(And(Eq(s 3)(w 4))(Eq(s 0)(Succ(w 3)))))(root:derives G(Eq m(w 3)))
 (tq:derives G(tabs pass))(raw0:derives G(ArithmeticCheckerFacts.model(pass 3)(pass 2)(Succ(pass 3))))
 (go:selected_for with_grades G X Z w p s pass m D V M A):ArithmeticDevelopedRootFiring.selected_using cutread stamp_observer G X Z w p s pass m D V M A.
Proof.
 intros K f fn x T o uf ux bl br more old picked shift restore et el ranks form cut.
 refine(go K f fn x T o uf ux bl br more old picked shift restore et el ranks form cut _).
 assert(path:purchase K(rx f X)(rr f w)(rn f(s 0))(rn f(s 1))x T o(rr f pass)(rn f m)(rn f V)).
 {
 eapply(from_source K(rx f X)(rr f w)(rn f(s 0))(rn f(s 1))fn x T o(rr f pass)(rn f m)(rn f D)(rn f V)).
 - lift more cfg conditions_rename.
 - exact(more _ root).
 - exact(more _ (and_right _ _ _ address)).
 - apply ArithmeticDiscreteOrder.reflects;eapply right_equality;[exact(more _ (and_right _ _ _ address))|eapply left_equality;[apply successor;exact(more _ (and_left _ _ _ address))|exact cut]].
 - lift more replace ArithmeticTypedEnvironmentSyntax.typing_rename.
 - exact old.
 - exact form.
 - lift more mac ArithmeticOccurrenceCopyDescent.models_ren.
 - exact restore.
 - pose proof(more _ tq)as table;unfold tabs in table;rewrite ArithmeticLiftedPassProgram.model_ren in table;exact table.
 - lift more raw0 ArithmeticCheckerFacts.model_rename. }
 destruct with_grades;[split;[exact path|]|exact path].
 exact(price_from_source K(rx f X)(rr f w)(rn f(s 0))(rn f(s 1))fn x T o(rn f V)
 ltac:(lift more cfg conditions_rename)old shift ranks form).
Qed.
Definition at_selected:=at_selected_for false.
Definition exposure_for with_grades G X Z w D V p (s:nat->term)n t l u a M A:=forall J f N F L Y B,mv G J f->derives J(Eq N(rn f(w 3)))->
 derives J(hist(rr f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(rr f p)N F L Y B)->
 suffix J(rr f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 selected_for with_grades J(rx f X)(rn f Z)(rr f w)(rr f p)(rr f s)(fields(rr f p))N(rn f D)(rn f V)(rename_parameters f M)(rename_formula f A).
Definition exposure:=exposure_for false.
Definition witnessed_for with_grades G X Z w D V p s n t l u a A:=forall J f M,mv G J f->derives J(conditions M)->derives J(inc(obs(rx f X))M)->
 exposure_for with_grades J(rx f X)(rn f Z)(rr f w)(rn f D)(rn f V)(rr f p)(rr f s)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)M(rename_formula f A).
Definition witnessed:=witnessed_for false.
Theorem at_origin_for with_grades G X Z P w Q U D V T oh th p q s n t l u a i j A(small:bounded A)
 (gr:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (machine:derives G(bank p))(r:derives G(ready p q))(fr:derives G(ArithmeticParallelPassObservation.frame q))(last:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (root:derives G(Le n(w 3)))(level:derives G(ArithmeticDevelopedSourcePolicy.depth w))(paid:derives G(law X w V))(go:witnessed_for with_grades G X Z w D V p s n t l u a A):derives G A.

Proof.
 pose(pos0:=ArithmeticDevelopedRootDomainReturn.root_position G X Z P w p s n t l i j hit b root).
 pose(site:=ArithmeticDevelopedRootReadReturn.address G X P w s(and_left _ _ _ pos0)(and_right _ _ _ pos0)level).
 pose(repl:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant G X Z P w Q U D V T oh th gr)).
 pose(md:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ gr)))).
 pose(mac:=and_right _ _ _ (and_right _ _ _ md)).
 eapply(ArithmeticDevelopedRootReadReturn.signed_at_origin G X Z P w Q U D V T oh th p q s n t l u a i j A small gr hit machine r last b app0 non lam root level paid).
 intros J f M more cfg inside K g N F L Y B ext at0 route firing trail.
 pose proof(more _ r)as rp0;rewrite ArithmeticLiftedPassStorage.ready_ren in rp0.
 pose proof(ext _ rp0)as rp1;rewrite ArithmeticLiftedPassStorage.ready_ren in rp1.
 pose proof(more _ fr)as fr0;rewrite ArithmeticParallelPassObservation.frame_rename in fr0.
 eapply(at_selected_for with_grades K(rx g(rx f X))(rn g(rn f Z))(rr g(rr f w))(rr g(rr f p))(rr g(rr f s))(fields(rr g(rr f p)))N(rn g(rn f D))(rn g(rn f V))(rename_parameters g M)(rename_formula g(rename_formula f A))).
 - pose proof(more _ (and_left _ _ _ (and_right _ _ _ gr)))as mp;rewrite conditions_rename in mp;lift ext mp conditions_rename.
 - pose proof(more _ repl)as mt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in mt;lift ext mt ArithmeticTypedEnvironmentSyntax.typing_rename.
 - pose proof(more _ mac)as machines;rewrite ArithmeticOccurrenceCopyDescent.models_ren in machines;lift ext machines ArithmeticOccurrenceCopyDescent.models_ren.
 - exact(ext _ (more _ site)).
 - exact at0.
 - exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rp1))).
 - exact(ArithmeticDevelopedRegisteredBeta.raw_table K(rr g(rr f p))(rr g(rr f q))rp1 ltac:(lift ext fr0 ArithmeticParallelPassObservation.frame_rename)).
 - exact(go J f M more cfg inside K g N F L Y B ext at0 route firing trail).
Qed.
Definition at_origin:=at_origin_for false.
Definition observed_for with_grades G X Z P w D V p n t l u a i j A:=forall J f s,mv G J f->
 derives J(point(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(key(rn f n)(rn f t)(rn f l))(rn f i)(rn f j)s)->
 witnessed_for with_grades J(rx f X)(rn f Z)(rr f w)(rn f D)(rn f V)(rr f p)s(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)(rename_formula f A).
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation asked:=(ArithmeticDevelopedFilteredDeadline.grant seed).
Local Abbreviation seen:=(ArithmeticFusedOccurrenceCopyDeep.observed ArithmeticFusedSelectedOrigins.motive(fixed asked)).
Local Abbreviation app:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Definition observed:=observed_for false.
Theorem at_site_for with_grades G X Z P w base Q U D V T oh th p q d old s r L C a h i j A(small:bounded A)
 (allow:derives G(ArithmeticUniformSweepSite.allowed(ArithmeticDevelopedDeclarationGate.permit X Z P w base Q U D V T oh th)p q))
 (S:ArithmeticUniformSweepSite.site G seen p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))(call:derives G(ArithmeticUniformSweepProvenance.call seen p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (N:derives G(ArithmeticUniformSweepBeta.post p s r d a h))(lambda:derives G(shape true(r 9)))
 (ask:derives G(ArithmeticFusedOccurrenceCopyRequests.key(fixed seed)true p(s 1)(app s)(label s)i j))
 (z:=ArithmeticFusedSelectedQueryPolicy.env p)(root:derives G(Le(s 1)(st z(w 3))))
 (go:observed_for with_grades G(sx z X)(st z Z)(sp z P)(ss z w)(st z D)(st z V)p(s 1)(app s)(label s)(r 9)a i j A):derives G A.
Proof.
 pose(grant0:=ArithmeticDevelopedDeclarationGate.at_site G X Z P w base Q U D V T oh th p q allow).
 eapply(ArithmeticDevelopedRegisteredBeta.prepare_site G X Z P w base Q U D V T oh th p q d old s r L C a h i j A small(and_left _ _ _ grant0)S E call F cp N lambda ask).
 intros J f line more size gr hit mac ready0 fr step bd app0 non lam.
 eapply(at_origin_for with_grades);[apply ArithmeticInductionSyntax.rename_bounded;exact small|exact gr|exact hit|exact mac|exact ready0|exact fr|exact step|exact bd|exact app0|exact non|exact lam|exact(more _ root)|exact size|lift more (and_right _ _ _ grant0) ArithmeticDevelopedDeclarationPolicy.law_ren|exact(go J f line more hit)].
Qed.
Definition at_site:=at_site_for false.
Definition at_priced_site:=at_site_for true.
End ArithmeticDevelopedRootProductSite.
Print Assumptions ArithmeticDevelopedRootProductSite.at_selected.
Print Assumptions ArithmeticDevelopedRootProductSite.at_site.
Print Assumptions ArithmeticDevelopedRootProductSite.at_priced_site.
