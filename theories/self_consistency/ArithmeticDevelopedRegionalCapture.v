(** Regional prices at a registered captured application. At the physical
    launch the copied operator either has the old signed binder prices or
    can use a regional neutral offer. For a copied lambda the module also
    derives the domain and body grades at each observed endpoint. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
  StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticBinaryConstructors
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticDevelopedClassifierOperators
  ArithmeticDevelopedFiringDecrease ArithmeticDevelopedLambdaFlow ArithmeticDevelopedNextPassPrice
  ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalHistory ArithmeticDevelopedNormalObserver
  ArithmeticDevelopedNormalSupply ArithmeticDevelopedObservedNode ArithmeticDevelopedOffsetContractum
  ArithmeticDevelopedOffsetLambda ArithmeticDevelopedOffsetLambdaPath ArithmeticDevelopedOffsetPrefix
  ArithmeticDevelopedPathInvariant ArithmeticDevelopedQueryPath ArithmeticDevelopedRegionalFiring
  ArithmeticDevelopedRegionalReturns ArithmeticDevelopedRegisteredChildren
  ArithmeticDevelopedReturnedBinderOrigin ArithmeticDevelopedSelectedZero ArithmeticDevelopedSourcePolicy
  ArithmeticDevelopedTerminalContractum ArithmeticDevelopedTerminalOffset ArithmeticDomainSyntax
  ArithmeticEquality ArithmeticFactTransport ArithmeticFusedOccurrenceCopyActiveLayer
  ArithmeticFusedOccurrenceCopyActivePrices ArithmeticFusedOccurrenceCopyCanonicalQuery
  ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
  ArithmeticFusedOccurrenceCopyOperatorCases ArithmeticFusedOccurrenceCopyRequests
  ArithmeticFusedOccurrenceCopyShiftOrigin ArithmeticFusedOccurrenceCopyShiftQuery
  ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineDemand
  ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedOccurrenceCopyTree ArithmeticFusedPathClosure
  ArithmeticFusedPathDeclarationNestedReturn ArithmeticFusedSelectedApplication
  ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedTypedMarkTable
  ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedZeroHead
  ArithmeticHereditaryNormalSetup ArithmeticLiftedPassRows ArithmeticLiftedPassStorage
  ArithmeticLogicalDeductions ArithmeticNormalInversion ArithmeticNormalizedFacts
  ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceVariableAction
  ArithmeticOffsetGradeRecovery ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram
  ArithmeticOffsetSubstitutionSetup ArithmeticOrderDeductions ArithmeticOriginalApplicationOccurrences
  ArithmeticPairDeductions ArithmeticRankStampNodes ArithmeticRankedCompactRows
  ArithmeticRankedGradeFunctionality ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases
  ArithmeticRankedRedexProgram ArithmeticSelectedLambdaComparison ArithmeticSelectedStampWitness
  ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction
  ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepSite EAProofTactics.

Module ArithmeticDevelopedRegionalCapture.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation shape := (ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation rn := rename_term.
Local Abbreviation rx := ArithmeticSelectedStampWitness.ren.
Local Abbreviation rr := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation src := ArithmeticSelectedLambdaComparison.source.
Local Abbreviation app := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation var := (unary TVar).
Local Abbreviation orig := ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation pick := ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation chart := ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation read0 := ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation rank := ArithmeticRankedRedexCases.model_at.
Local Abbreviation ent := ArithmeticRankedRedexCases.entry.
Local Abbreviation pars := ArithmeticUniformRankedNodes.pars.
Local Abbreviation tag := ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation pay := ArithmeticDevelopedRegionalFiring.payment.
Local Abbreviation auth := ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation base := ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation rp := ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation fixed := ArithmeticDevelopedOffsetLambda.fixed.
Local Abbreviation models := ArithmeticUniformStampObservers.models.
Local Abbreviation table := ArithmeticOffsetGradeRecovery.table.
Local Abbreviation cert := ArithmeticDevelopedOffsetLambda.certified.
Local Abbreviation key := ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation limits := ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation path := ArithmeticDevelopedQueryPath.path.
Local Abbreviation ready := ArithmeticLiftedPassStorage.ready.
Local Abbreviation reg := ArithmeticFusedSelectedIndexedQuery.contents.
Local Abbreviation bind := ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation query := ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Ltac eqs := repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].

Local Lemma request_coordinates G X box m E f x U o j fl xl d N xg xh
 (old:derives G(rank(src X)))(physical:derives G(rank box))
 (caller:derives G(orig X m E f x U o))(mark:derives G(Eq(tag j fl xl)(ArithmeticFusedSelectedApplication.label o)))
 (right:derives G(ent box d N x xl xg xh)):derives G(And(Eq xg(o 3))(Eq j(o 5))).
Proof.
 pose(head:=ArithmeticPairDeductions.first _ _ _ _ _ mark).
 pose(label:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ mark)).
 pose(payload:=and_right _ _ _ (and_right _ _ _ caller)).
 assert(signed:derives G(ent(src X)Zero m x(o 12)(o 3)(o 13)))by(exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ payload))))))).
 assert(actual:derives G(ent box d N x(o 12)xg xh))by(eapply ArithmeticFactTransport.transport;[|exact right];eqs).
 exact(and_intro _ _ _ (ArithmeticRankedGradeFunctionality.unique _ box(src X)_ _ _ _ _ _ _ _ _ _ physical old actual signed)head).
Qed.

Local Lemma rigid G X n E fn x C o (ok:derives G(conditions(obs X)))(caller:derives G(orig X n E fn x C o)):derives G(Not(shape fn)).
Proof.
 pose(norm:=and_left _ _ _ (and_left _ _ _ caller));pose(atom:=and_left _ _ _ (ArithmeticFusedZeroHead.children G(obs X)ArithmeticBinaryConstructors.AppNode n fn x ok norm)).
 apply imp_intro;eapply(ArithmeticDevelopedLambdaFlow.open_head _ fn _ (here G _)).
 intros J f A t more eq0.
 pose proof(more _ (under _ _ _ ok))as m;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in m.
 pose proof(more _ (under _ _ _ atom))as h;rewrite ArithmeticNormalizedFacts.fact_rename in h.
 eapply(ArithmeticNormalInversion.atomic_no_lambda J _ _ _ _ _ (rn f n)A t(ArithmeticHereditaryNormalSetup.normal_model _ _ m)).
 eapply ArithmeticFactTransport.transport;[|exact h];eqs.
Qed.

Local Lemma forced G X Z P w Q U D V T oh th a f x C j fl xl o s3 s5 xx bl g rg rh
 (grant:derives G(auth X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w a(app f x)(tag j fl xl)(app s3 xx)(tag g s5 bl)C rg rh))
 (caller:derives G(orig X(a 0)(a 1)f x C o))(literal:derives G(shape s3)):
 derives G(And(pick(base w)(a 3)f)(And(Eq s3(a 5))(Eq s5(w 6)))).
Proof.
 pose(pos:=and_right _ _ _ (and_left _ _ _ at0)).
 pose(copy:=and_right _ _ _ (and_right _ _ _ pos)).
 pose(banks:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ grant)))).
 pose(machine:=and_right _ _ _ (and_right _ _ _ banks)).
 pose(kids:=ArithmeticOccurrenceCopyDescent.application G(base w)(a 3)(a 5)(w 6)f x fl xl j s3 xx s5 bl g machine copy).
 pose(cases:=ArithmeticFusedOccurrenceCopyChoice.classify G(base w)(a 3)(a 5)(w 6)f fl s3 s5 machine(and_left _ _ _ (and_right _ _ _ kids))literal).
 pose(rigid:=rigid G X(a 0)(a 1)f x C o(and_left _ _ _ (and_right _ _ _ grant))caller).
 eapply or_elim;[exact cases|apply false_elim;eapply imp_elim;[apply under;exact rigid|apply here]|].
 apply and_intro;[eapply and_left;apply here|do 2 eapply and_right;apply here].
Qed.

(** A ranked source and its observed offset have the same outer constructor
    when the offset result is a lambda. No bound on the amount is needed. *)
Local Lemma before_offset G bank W R U k amount t l d n g h y
 (ranked:derives G(rank bank))(old:derives G(ent bank d n t l g h))
 (model0:derives G(ArithmeticOffsetShiftProgram.model W R(Succ W)U(Succ W)))
 (off:derives G(ArithmeticOffsetShiftProgram.fact U(Succ W)k amount t y))(out:derives G(shape y)):
 derives G(shape t).
Proof.
 eapply(ArithmeticDevelopedLambdaFlow.open_head G y _ out);intros J f A b more eq0.
 rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 pose proof(more _ off)as shift;rewrite ArithmeticOffsetShiftProgram.fact_rename in shift.
 assert(at_lam:derives J(ArithmeticOffsetShiftProgram.fact(rn f U)(Succ(rn f W))(rn f k)(rn f amount)(rn f t)(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact shift];eqs).
 eapply(ArithmeticFusedOccurrenceCopyShiftOrigin.at_node J(rr f bank)(rn f W)(rn f R)(rn f U)(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)
   (rn f k)(rn f amount)ArithmeticBinaryConstructors.LamNode A b _).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more ranked).
 - unfold ent,ArithmeticRankedRedexCases.entry in old|-*;lift more old ArithmeticRankedRedexProgram.fact_rename.
 - lift more model0 ArithmeticOffsetShiftProgram.model_rename.
 - exact at_lam.
 - intros K z bit v step;cbn zeta;intros depth same stamp children left right;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
   eapply ArithmeticFusedOccurrenceCopyHead.shape_at;apply symmetry;exact same.
Qed.

Local Lemma original_head G X Z P w Q U D V T oh th a f x C j fl xl t l xx bl g rg rh
 (grant:derives G(auth X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w a(app f x)(tag j fl xl)(app t xx)(tag g l bl)C rg rh))
 (raw:derives G(Eq t(a 5)))(literal:derives G(shape t)):derives G(shape(w 5)).
Proof.
 pose(pos:=and_right _ _ _ (and_left _ _ _ at0)).
 pose(state:=and_right _ _ _ (and_left _ _ _ pos)).
 pose(shift:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 pose(fund:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ grant))).
 pose(machine:=ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ (and_left _ _ _ fund))).
 pose(banks:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ grant)))).
 assert(sig0:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by field grant.
 pose(row0:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ sig0)))).
 eapply(before_offset G(src X)_ _ _ Zero(a 2)(w 5)(w 6)Zero(w 3)(w 7)oh t (and_left _ _ _ banks)row0 machine).
 - eapply ArithmeticFactTransport.transport;[|exact shift];eqs.
 - exact literal.
Qed.

(** Eliminate the original signed application once. The callback receives
    the shifted replacement's zero-cap row and its two witnessed prices in
    the same checker, after transport from the old operand row and stamp. *)
Local Lemma with_priced_capture G X Z P w Q U D V T oh th p a f x C j fl xl t l xx bl fee rg rh cap N xg xh goal
 (grant : derives G (auth X Z P w Q U D V T oh th))
 (at0 : derives G (reg X Z P w (a 0)(a 1)(a 2)(a 3)(a 4)(a 5)
    (app f x)(tag j fl xl)(app t xx)(tag fee l bl) C rg rh))
 (lambda : derives G (shape t)) (bank : derives G (models p))
 (right : derives G (ArithmeticUniformStampObservers.row p cap N x xl xg xh))
 (use : forall J z W A R B, ArithmeticSourceModelWitnesses.extends G J z ->
   derives J (rank (table W A R B)) ->
   derives J (ent (table W A R B) Zero (rn z (a 4))(rn z t)(rn z l)(rn z (w 7))(rn z oh)) ->
   derives J (read0 (table W A R B)(rn z (a 4))(rn z t)(rn z l)(rn z xg)(rn z j)) ->
   derives J (rename_formula z goal)) : derives G goal.
Proof.
 assert(chart0:derives G(chart X Z))by field grant.
 eapply(ArithmeticFusedSelectedTypedMarkView.application G X Z(a 0)(a 1)f x C(tag j fl xl)_ chart0(and_left _ _ _ (and_right _ _ _ at0))).
 intros J z o more coord orig _ _.
 unfold tag in coord;rewrite !ArithmeticCallSyntax.pair_rename in coord.
 pose proof(more _ grant)as license;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in license.
 pose proof(more _ at0)as prereg;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren,!ArithmeticBinaryConstructors.binary_rename in prereg.
 unfold tag in prereg;rewrite !ArithmeticCallSyntax.pair_rename in prereg.
 pose proof(more _ lambda)as lit;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in lit.
 pose(which:=forced J(rx z X)(rn z Z)(rp z P)(ren z w)(rn z Q)(rn z U)(rn z D)(rn z V)(rn z T)(rn z oh)(rn z th)
   (ren z a)(rn z f)(rn z x)(rn z C)(rn z j)(rn z fl)(rn z xl)o(rn z t)(rn z l)(rn z xx)(rn z bl)(rn z fee)(rn z rg)(rn z rh)license prereg orig lit).
 pose(raw:=and_left _ _ _ (and_right _ _ _ which));pose(stamp:=and_right _ _ _ (and_right _ _ _ which)).
 pose(was:=original_head J(rx z X)(rn z Z)(rp z P)(ren z w)(rn z Q)(rn z U)(rn z D)(rn z V)(rn z T)(rn z oh)(rn z th)
   (ren z a)(rn z f)(rn z x)(rn z C)(rn z j)(rn z fl)(rn z xl)(rn z t)(rn z l)(rn z xx)(rn z bl)(rn z fee)(rn z rg)(rn z rh)license prereg raw lit).
 pose proof(more _ bank)as mp;rewrite ArithmeticUniformStampObservers.models_ren in mp.
 pose proof(more _ right)as child;rewrite ArithmeticUniformStampObservers.row_ren in child.
 pose(machines:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ license)))).
 pose(coords:=request_coordinates J(rx z X)(pars(ren z p))_ _ _ _ _ _ _ _ _ _ _ _ _
   (and_left _ _ _ machines)(and_left _ _ _ (and_right _ _ _ mp))orig coord(and_left _ _ _ child)).
 pose(pos:=and_right _ _ _ (and_left _ _ _ prereg)).
 eapply(ArithmeticDevelopedTerminalContractum.observation J(rx z X)(rn z Z)(rp z P)(ren z w)(rn z Q)(rn z U)(rn z D)(rn z V)(rn z T)(rn z oh)(rn z th)
   (rn z(a 0))(rn z(a 1))(rn z(a 2))(rn z(a 3))(rn z(a 4))(rn z(a 5))(rn z f)(rn z x)(rn z C)o(rn z t)(rn z l)_ license(and_left _ _ _ pos)orig(and_left _ _ _ which)was raw stamp).
 intros K h W A R depth later mat entry rd.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(combined:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later).
 eapply (use K (fun i=>h(z i)) W A R depth combined).
 - exact mat.
 - change (rr z w 7) with (rn z(w 7)) in entry. repeat rewrite rename_term_comp in entry. exact entry.
 - rewrite <- (rename_term_comp (a 4) h z), <- (rename_term_comp t h z), <- (rename_term_comp l h z), <- (rename_term_comp xg h z), <- (rename_term_comp j h z).
   eapply ArithmeticDevelopedReturnedBinderOrigin.regrade;[exact rd| |];
     apply symmetry;first[exact(later _ (and_left _ _ _ coords))|exact(later _ (and_right _ _ _ coords))].
Qed.

Local Lemma lambda_at_row G X Z P w Q U D V T oh th p a f x C j fl xl t l xx bl fee rg rh cap N xg xh d m rate flag
 (grant:derives G(auth X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w a(app f x)(tag j fl xl)(app t xx)(tag fee l bl)C rg rh))
 (literal:derives G(shape t))(bank:derives G(models p))
 (right:derives G(ArithmeticUniformStampObservers.row p cap N x xl xg xh))
 (out:derives G(ArithmeticDevelopedObservedNode.atom0 p m t l d rate flag)):
 derives G(pay p m t l xg j).
Proof.
 apply or_left,ArithmeticFusedOccurrenceCopyCanonicalQuery.at_lambda.
 eapply (with_priced_capture G X Z P w Q U D V T oh th p a f x C j fl xl t l xx bl fee rg rh cap N xg xh _ grant at0 literal bank right).
 intros J h W B R level mv md row rd;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 eapply ArithmeticDevelopedTerminalOffset.register;[exact md| |exact rd|lift mv out ArithmeticDevelopedObservedNode.atom_ren].
 pose proof(mv _ bank)as models1;rewrite ArithmeticUniformStampObservers.models_ren in models1.
 exact(and_left _ _ _ (and_right _ _ _ models1)).
Qed.

(** Pay a literal lambda at its physical launch. The registered checker
    and the physical sweep may record the subject at different depths. *)
Theorem at_lambda G X Z P w Q U D V T oh th p q cb pol s r d old A a f x C j fl xl xx bl g rg rh
 v z i cap fg fh xg xh k replacement mark price
 (grant:derives G(auth X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w a(app f x)(tag j fl xl)(app(s 3)xx)(tag g(s 5)bl)C rg rh))
 (literal:derives G(shape(s 3)))
 (site:ArithmeticUniformSweepSite.site G A p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (loc:ArithmeticFusedOccurrenceCopyActiveLayer.location G(query ArithmeticDevelopedRegionalFiring.family)p cb pol s r false v z f x j i fl xl cap fg fh xg xh k replacement mark price):
 derives G(pay p(s 1)(s 3)(s 5)xg j).
Proof.
 destruct loc as [_ _ _ _ right _ _ _].
 eapply(lambda_at_row G X Z P w Q U D V T oh th p a f x C j fl xl (s 3)(s 5) xx bl g rg rh cap (Succ(z 1)) xg xh (s 0)(s 1)(s 7)(s 8));
   [exact grant|exact at0|exact literal|exact(and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 site))|
    exact right|exact(snd(ArithmeticUniformSweepSite.checked site))].
Qed.

Local Lemma read_node G p w m u a i j (bank:derives G(models p))(mw:derives G(rank w))
 (observed:derives G(ArithmeticDevelopedObservedNode.now p m u a))(seen:derives G(read0 w m u a i j)):
 derives G(read0(pars p)m u a i j).
Proof.
 eapply(ArithmeticDevelopedObservedNode.open_node G p m u a _ observed).
 intros J f d g h more present;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(more _ bank)as m0;rewrite ArithmeticUniformStampObservers.models_ren in m0.
 eapply ArithmeticDevelopedTerminalOffset.register;[exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more mw)|exact(and_left _ _ _ (and_right _ _ _ m0))|lift more seen ArithmeticFusedOccurrenceCopyInterface.reading_ren|exact present].
Qed.

Local Lemma reached_read G p A B C D n t l m u a i j
 (bank:derives G(models p))(old:derives G(rank(table A B C D)))
 (src:limits G p n t l)(dst:limits G p m u a)(route:derives G(ArithmeticDevelopedOffsetPrefix.path p(key n t l)(key m u a)))
 (seed:derives G(cert(table A B C D)n t l i j))(node:derives G(ArithmeticDevelopedObservedNode.now p m u a)):
 derives G(read0(pars p)m u a i j).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R Z Y U T more fresh.
 rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose(w:=table(rn f A)(rn f B)(rn f C)(rn f D)).
 assert(w0:derives J(rank w))by exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more old).
 pose proof(more _ seed)as start;rewrite ArithmeticDevelopedOffsetLambda.cert_ren in start.
 assert(seed1:derives J(cert w(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)))
 by(erewrite <-ArithmeticDevelopedOffsetLambda.cert_ext;[exact start|intros [|[|[|k]]];reflexivity]).
 pose proof(more _ route)as tr;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in tr.
 pose proof(more _ bank)as mp;rewrite ArithmeticUniformStampObservers.models_ren in mp.
 pose proof(more _ node)as present;rewrite ArithmeticDevelopedObservedNode.now_ren in present.
 pose(results:=ArithmeticDevelopedOffsetLambdaPath.along J(ren f p)(rn f A)(rn f B)(rn f C)(rn f D)R Z Y U T(rn f n)(rn f t)(rn f l)(rn f m)(rn f u)(rn f a)(rn f i)(rn f j)
   fresh mp w0(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more src)
   (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more dst)tr seed1).
 eapply or_elim;[exact results| |].
 - eapply(read_node _ _ w);[apply under;exact mp|apply under;exact w0|apply under;exact present|eapply and_right;apply here].
 - eapply(read_node _ _ (fixed(ren f p)R Z));[apply under;exact mp|apply under;exact(ArithmeticDevelopedNormalObserver.ranks _ _ _ _ _ _ _ fresh)|apply under;exact present|eapply and_right;apply here].
Qed.

(** Read the endpoint of an arbitrary finite interleaving of observed passes
    and offsets from the specific registered capture. The destination rank
    row supplies storage, and contains neither requested component price. *)
Theorem reading_after_lambda_capture G X Z P w Q U D V T oh th p q a f x C j fl xl t l xx bl fee rg rh cap N xg xh m y mark
 (grant:derives G(auth X Z P w Q U D V T oh th))
 (at0:derives G(reg X Z P w(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(app f x)(tag j fl xl)(app t xx)(tag fee l bl)C rg rh))
 (lambda:derives G(shape t))(bank:derives G(models p))(grid:derives G(ready p q))
 (right:derives G(ArithmeticUniformStampObservers.row p cap N x xl xg xh))
 (start:limits G p(a 4)t l)(stop:limits G p m y mark)(route:derives G(path p(key(a 4)t l)(key m y mark)))
 (node:derives G(ArithmeticDevelopedObservedNode.now p m y mark)):
 derives G(read0(pars p)m y mark xg j).
Proof.
 eapply (with_priced_capture G X Z P w Q U D V T oh th p a f x C j fl xl t l xx bl fee rg rh cap N xg xh _ grant at0 lambda bank right).
 intros J z W A R B more md row rd;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(more _ bank)as mp;rewrite ArithmeticUniformStampObservers.models_ren in mp.
 pose(begins:=ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more start).
 pose(ends:=ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more stop).
 eapply(reached_read J(ren z p)W A R B _ _ _ _ _ _ _ _ mp md begins ends).
 - eapply ArithmeticDevelopedNormalHistory.offsets;[exact md|exact row|exact mp|lift more grid ArithmeticLiftedPassStorage.ready_ren|exact begins|exact ends|].
   pose proof(more _ route)as walk;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in walk;exact walk.
 - apply and_intro;[eapply ArithmeticDevelopedNormalClass.pack;exact row|exact rd].
 - lift more node ArithmeticDevelopedObservedNode.now_ren.
Qed.

(** The regional comparison callback at the actual launch of a copied lambda. *)
Theorem comparisons_at_location G X Z P w Q U D V T oh th p q cb pol s r d old A a f x C j fl xl xx bl fee rg rh
 v z i cap fg fh xg xh k replacement mark price
 (grant:derives G(auth X Z P w Q U D V T oh th))
 (at0:derives G(reg X Z P w(a 0)(a 1)(a 2)(a 3)(s 1)(a 5)(app f x)(tag j fl xl)(app(s 3)xx)(tag fee(s 5)bl)C rg rh))
 (lambda:derives G(shape(s 3)))(grid:derives G(ready p q))
 (site:ArithmeticUniformSweepSite.site G A p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (loc:ArithmeticFusedOccurrenceCopyActiveLayer.location G(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticDevelopedRegionalFiring.family)
    p cb pol s r false v z f x j i fl xl cap fg fh xg xh k replacement mark price):
 ArithmeticDevelopedRegionalReturns.comparisons G p(key(s 1)(s 3)(s 5))xg j.
Proof.
 pose(bank:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 site)).
 pose(row0:=snd(ArithmeticUniformSweepSite.checked site)).
 pose(fields:=ArithmeticRankedCompactRows.field G(pars p)(s 0)(s 1)(s 3)(s 5)(s 7)(s 8)).
 assert(src:limits G p(s 1)(s 3)(s 5))by(exact(pair(pair(fields 1 row0)(fields 2 row0))(fields 3 row0))).
 destruct loc as [_ _ _ _ right _ _ _].
 intros J h z0 more room past edge;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in past.
 pose(last:=ArithmeticDevelopedQueryPath.one J(ren h p)z0 false room edge).
 pose(walk:=ArithmeticFusedPathClosure.compose _ _ _ _ _ _ past last).
 pose(addr:=fun i=>match i with 4=>rn h(s 1)|_=>rn h(a i)end).
 pose proof(more _ at0)as oldrow;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren,!ArithmeticBinaryConstructors.binary_rename in oldrow.
 unfold tag in oldrow;rewrite !ArithmeticCallSyntax.pair_rename in oldrow.
 apply imp_intro,under.
 eapply(reading_after_lambda_capture J(rx h X)(rn h Z)(rp h P)(ren h w)(rn h Q)(rn h U)(rn h D)(rn h V)(rn h T)(rn h oh)(rn h th)
   (ren h p)(ren h q)addr(rn h f)(rn h x)(rn h C)(rn h j)(rn h fl)(rn h xl)(rn h(s 3))(rn h(s 5))(rn h xx)(rn h bl)(rn h fee)
   (rn h rg)(rn h rh)(rn h cap)(Succ(rn h(z 1)))(rn h xg)(rn h xh)(z0 0)(z0 4)(z0 5)).
 - lift more grant ArithmeticDevelopedFiringDecrease.facts_ren.
 - exact oldrow.
 - lift more lambda ArithmeticFusedOccurrenceCopyHead.shape_ren.
 - lift more bank ArithmeticUniformStampObservers.models_ren.
 - lift more grid ArithmeticLiftedPassStorage.ready_ren.
 - lift more right ArithmeticUniformStampObservers.row_ren.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more src).
 - repeat split;apply room;lia.
 - exact walk.
 - exact(and_right _ _ _ edge).
Qed.

(** Compare the requested pair with the literal binder stamp and observed body row. *)
Theorem actual_pair G X Z P w Q U D V T oh th p q (a:nat->term) f x C j fl xl t l xx bl fee rg rh cap N xg xh
 m A b total dom left right bc body_grade body_flag
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticFusedSelectedIndexedQuery.contents X Z P w(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)
    (app f x)(tag j fl xl)(app t xx)(tag fee l bl)C rg rh))
 (head:derives G(ArithmeticFusedOccurrenceCopyHead.shape true t))(bank:derives G(ArithmeticUniformStampObservers.models p))
 (pass_tables:derives G(ArithmeticLiftedPassStorage.ready p q))(operand:derives G(ArithmeticUniformStampObservers.row p cap N x xl xg xh))
 (src:limits G p(a 4)t l)(dst:limits G p m(lam A b)(bind total dom left right))
 (history:derives G(ArithmeticDevelopedQueryPath.path p(key(a 4)t l)(key m(lam A b)(bind total dom left right))))
 (present:derives G(ArithmeticDevelopedObservedNode.now p m(lam A b)(bind total dom left right)))
 (body:derives G(ent(pars p)bc(Succ m)b right body_grade body_flag)):
 derives G(And(Eq xg dom)(Eq j body_grade)).
Proof.
 exact(ArithmeticFusedOccurrenceCopyActivePrices.pair G(pars p)m A b total dom left right xg j bc body_grade body_flag
   (and_left _ _ _ (and_right _ _ _ bank))
   (reading_after_lambda_capture G X Z P w Q U D V T oh th p q a f x C j fl xl t l xx bl fee rg rh cap N xg xh
     m(lam A b)(bind total dom left right)grant at0 head bank pass_tables operand src dst history present)body).
Qed.

Local Lemma payment_ren p n t l i j f :
 rename_formula f (pay p n t l i j) = pay (ren f p)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof.
 unfold pay, ArithmeticDevelopedRegionalFiring.payment, ArithmeticFusedOccurrenceCopyRequests.key, Not.
 cbn [rename_formula]; rewrite ArithmeticRankedOccurrenceInduction.test_rename,
   ArithmeticFusedOccurrenceCopyHead.shape_ren, ArithmeticUniformStampObservers.rank_ren,
   ArithmeticDevelopedNextPassPrice.next_ren, ArithmeticFusedOccurrenceCopyTree.key_ren; reflexivity.
Qed.

(** Recover a zero-cap witness for the actual shifted replacement from the
    original signed grant. A later neutral RHS can use it at any mixed
    history length and for the caller's own requested grades. *)
Theorem neutral_after_operand G X Z P w Q U D V T oh th p q (a:nat->term)
 source label copy mark C rg rh t l n m y b i j
 (grant:derives G(auth X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w a source label copy mark C rg rh))
 (placed:derives G(Eq t(a 5)))(stamped:derives G(Eq l(w 6)))
 (bank:derives G(models p))(grid:derives G(ready p q))
 (start:limits G p n t l)(stop:limits G p m y b)
 (route:derives G(path p(key n t l)(key m y b)))(neutral:derives G(Not(shape y))):
 derives G(pay p m y b i j).
Proof.
 pose(position:=and_right _ _ _ (and_left _ _ _ at0)).
 eapply (ArithmeticDevelopedSelectedZero.at_depth G X Z P w Q U D V T oh th (a 0)(a 1)(a 2)(a 4)(a 5)t l _ grant
   (and_right _ _ _ (and_left _ _ _ position))).
 - eapply(ArithmeticRankStampNodes.visible G(obs X)(a 0)(a 1)source C 0);field(and_right _ _ _ at0).
 - exact placed.
 - exact stamped.
 - intros J f W R dep A mv checked row;rewrite payment_ren.
   eapply(ArithmeticDevelopedRegionalReturns.after_normal_at J(ren f p)(ren f q)(table W A R dep)
     (rn f(a 4))(rn f n)(rn f t)(rn f l)(rn f(w 7))(rn f oh)(rn f m)(rn f y)(rn f b)).
   + lift mv bank ArithmeticUniformStampObservers.models_ren.
   + lift mv grid ArithmeticLiftedPassStorage.ready_ren.
   + exact checked.
   + exact row.
   + exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ mv start).
   + exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ mv stop).
   + pose proof(mv _ route)as walk;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in walk;exact walk.
   + pose proof(mv _ neutral)as flat;unfold Not in flat;cbn[rename_formula]in flat;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in flat;exact flat.
Qed.

(** The physical pick determines only the old variable name. Invert that
    variable's move in the original copy table, at the original cutoff. *)
Local Lemma variable_image G cb k original cut replacement mark f fl t l limit
 (hit:derives G(pick cb k f))(md:derives G(ArithmeticOccurrenceCopyDescent.models original))
 (motion:derives G(ArithmeticOccurrenceCopyDescent.move original cut replacement mark f fl t l))
 (room:derives G(Le t limit)):
 derives G(Or(ArithmeticFusedOccurrenceCopySpineClosed.inert limit t)(And(Eq t replacement)(Eq l mark))).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true cb k f Zero Zero Zero);[exact hit|].
 intros J z v more _ name.
 pose proof(more _ motion)as moved;rewrite ArithmeticOccurrenceCopyDescent.move_ren in moved.
 assert(copy:derives J(ArithmeticOccurrenceCopyDescent.move(ren z original)(rn z cut)(rn z replacement)(rn z mark)
   (var(v 0))(rn z fl)(rn z t)(rn z l))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact moved]|
                    eapply ArithmeticFactTransport.transport;[|eapply and_right;exact moved]];eqs;apply(and_left _ _ _ name). }
 cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 eapply(ArithmeticOccurrenceVariableAction.copy J(ren z original)(rn z cut)(rn z replacement)(rn z mark)(v 0)(rn z fl)(rn z t)(rn z l));
 [lift more md ArithmeticOccurrenceCopyDescent.models_ren|exact copy|].
 intros K h ext;split.
 - intros c subject decoration;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
   apply or_left;eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply symmetry;exact subject|].
   apply ArithmeticFusedOccurrenceCopySpineClosed.variable.
   eapply ArithmeticOrderDeductions.left_equality;[exact subject|exact(ext _ (more _ room))].
 - intros _ subject decoration;apply or_right,and_intro;assumption.
Qed.

(** The captured half of a regional firing. The source row registers the
    charged old application and puts its copied left child at the current
    RHS and stamp. The original registration and physical launch may have different depths. *)
Theorem at_capture G X Z P w Q U D V T oh th p q cb pol s r d old A (a:nat->term)
 f x C j fl xl xx bl fee rg rh v z i cap fg fh xg xh k replacement mark price
 (grant:derives G(auth X Z P w Q U D V T oh th))
 (at0:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w a
    (app f x)(tag j fl xl)(app(s 3)xx)(tag fee(s 5)bl)C rg rh))
 (grid:derives G(ready p q))
 (site:ArithmeticUniformSweepSite.site G A p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (loc:ArithmeticFusedOccurrenceCopyActiveLayer.location G(query ArithmeticDevelopedRegionalFiring.family)
    p cb pol s r false v z f x j i fl xl cap fg fh xg xh k replacement mark price)
 (capture:derives G(ArithmeticDevelopedClassifierOperators.captured p cb
    (ArithmeticFusedOccurrenceCopyOperatorCases.fields z k replacement mark price f fl cap fg fh v))):
 derives G(pay p(s 1)(s 3)(s 5)xg j).
Proof.
 assert(bank:derives G(models p))by exact(and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 site)).
 pose(output:=snd(ArithmeticUniformSweepSite.checked site)).
 pose(bounds:=ArithmeticRankedCompactRows.field G(pars p)(s 0)(s 1)(s 3)(s 5)(s 7)(s 8)).
 assert(fit:limits G p(s 1)(s 3)(s 5))by exact(pair(pair(bounds 1 output)(bounds 2 output))(bounds 3 output)).
 destruct loc as [_ _ _ _ right _ _ _].
 eapply or_elim;[apply classical with(A:=shape(s 3))| |].
 - eapply(lambda_at_row _ X Z P w Q U D V T oh th p a f x C j fl xl (s 3)(s 5) xx bl fee rg rh
     cap (Succ(z 1)) xg xh (s 0)(s 1)(s 7)(s 8));first[apply here|apply under;assumption].
 - assert(hit:derives G(pick cb k f)).
   { eapply or_elim;[exact capture| |];eapply and_left;eapply and_right;apply here. }
   pose(pos:=and_right _ _ _ (and_left _ _ _ at0)).
   pose(copy:=and_right _ _ _ (and_right _ _ _ pos)).
   pose(charts:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ grant)))).
   pose(machine:=and_right _ _ _ (and_right _ _ _ charts)).
   pose(kids:=ArithmeticOccurrenceCopyDescent.application G(base w)(a 3)(a 5)(w 6) f x fl xl j (s 3) xx (s 5) bl fee machine copy).
   pose(capacity:=ArithmeticFusedOccurrenceCopySpineDemand.carrier p).
   assert(room:derives G(Le(s 3)capacity))by(eapply ArithmeticOrderDeductions.transitive;[exact(bounds 2 output)|apply ArithmeticLiftedPassRows.rank_room]).
   pose(image:=variable_image G cb k (base w)(a 3)(a 5)(w 6) f fl(s 3)(s 5)capacity hit machine (and_left _ _ _ (and_right _ _ _ kids)) room).
   eapply or_elim;[apply under;exact image| |].
   + apply or_left;eapply ArithmeticFusedOccurrenceCopySpineDemand.offer;[do 2 apply under;exact output|apply here].
   + eapply(neutral_after_operand _ X Z P w Q U D V T oh th p q a (app f x)(tag j fl xl)(app(s 3)xx)(tag fee(s 5)bl) C rg rh
       (s 3)(s 5)(s 1)(s 1)(s 3)(s 5)xg j).
     * do 2 apply under;exact grant.
     * do 2 apply under;exact at0.
     * eapply and_left;apply here.
     * eapply and_right;apply here.
     * do 2 apply under;exact bank.
     * do 2 apply under;exact grid.
     * destruct fit as [[bn bt] blab];repeat split;do 2 apply under;assumption.
     * destruct fit as [[bn bt] blab];repeat split;do 2 apply under;assumption.
     * apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedQueryPath.bounded_code;
         destruct fit as [[bn bt] blab];do 2 apply under;assumption.
     * apply under,here.
Qed.
End ArithmeticDevelopedRegionalCapture.

Print Assumptions ArithmeticDevelopedRegionalCapture.at_lambda.
Print Assumptions ArithmeticDevelopedRegionalCapture.reading_after_lambda_capture.
Print Assumptions ArithmeticDevelopedRegionalCapture.comparisons_at_location.
Print Assumptions ArithmeticDevelopedRegionalCapture.actual_pair.
Print Assumptions ArithmeticDevelopedRegionalCapture.neutral_after_operand.
Print Assumptions ArithmeticDevelopedRegionalCapture.at_capture.
