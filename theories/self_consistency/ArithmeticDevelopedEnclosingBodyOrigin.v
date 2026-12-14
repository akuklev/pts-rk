(** Invert the copy installed by the earlier beta on the registered caller's
    function edge. In the retained alternative the raw and stamped substitutions
    for the body end at the very fields consumed by the enclosing beta. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticPairDeductions
 ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticFactTransport ArithmeticArgumentPruning
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDomainSyntax
 ArithmeticRankedOccurrenceInduction ArithmeticStampCopyProgram ArithmeticStampCopyCases ArithmeticStampCopyViews
 ArithmeticRankedSelectionOrigin ArithmeticFusedRetainedLambda ArithmeticLiftedPassAgreementEffects
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticLiftedPassCases ArithmeticLiftedPassStorage
 ArithmeticDevelopedEnclosingCalleeEdge ArithmeticDevelopedEnclosingCallerLink ArithmeticDevelopedPhysicalCopyRules
 ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedRegisteredChildren ArithmeticUniformSweepBetaSource
 ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticOriginalApplicationOccurrences
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedPrefixSweep
 ArithmeticDevelopedQueryPath ArithmeticFusedPathClosure ArithmeticFusedOccurrenceCopyTree
 ArithmeticLiftedPassRows ArithmeticLiftedPassEdges ArithmeticLiftedPassFunctionality ArithmeticUniformStampObservers
 ArithmeticDevelopedObservedNode ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticRankedRedexCases
 ArithmeticOccurrenceBinderAction ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceCopyCarrier ArithmeticSelectedStampProgram
 ArithmeticDevelopedEnclosingRetainedLift ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedPathDeclarationNestedReturn.
Module ArithmeticDevelopedEnclosingBodyOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation fs:=(nat->term).
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation var:=(unary TVar). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation cp:=ArithmeticStampCopyProgram.copied.
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta. Local Abbreviation obs:=ArithmeticLiftedPassCases.observations.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Ltac stamp_ren H:=unfold bind in H;rewrite !ArithmeticCallSyntax.pair_rename in H.

(** Reading the copy from its destination supplies the original two child
    marks without a separate stamped-source hypothesis. *)
Local Lemma labels G V Z W R e k A b l h fee L H goal
 (model:derives G(ArithmeticStampCopyProgram.model V R(Succ W)Z))
 (copy:derives G(cp Z V e k(lam A b)l(bind h fee L H)))
 (go:forall K f a c,ext G K f->
   derives K(Eq(rn f l)(bind(rn f h)(rn f fee)a c))->
   derives K(cp(rn f Z)(rn f V)(rn f e)(rn f k)(rn f A)a(rn f L))->
   derives K(cp(rn f Z)(rn f V)(rn f e)(Succ(rn f k))(rn f b)c(rn f H))->
   derives K(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticStampCopyCases.invert G(ArithmeticStampCopyViews.parameters V Z R W));[exact model|exact copy|].
 intros K f more kind s en ek et el eo test data;rewrite ArithmeticBinaryConstructors.binary_rename in et;stamp_ren eo.
 destruct kind as [|[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate].
 destruct data as [left right].
 pose(header:=ArithmeticPairDeductions.first _ _ _ _ _ eo).
 pose(children:=ArithmeticPairDeductions.second _ _ _ _ _ eo).
 pose(cast_left:=ArithmeticPairDeductions.first _ _ _ _ _ children).
 pose(cast_right:=ArithmeticPairDeductions.second _ _ _ _ _ children).
 eapply(go K f(s 5)(s 6)more).
 - eapply transitivity;[apply symmetry;exact el|].
   apply ArithmeticCallCongruence.pair_equal;[exact header|apply eq_reflexivity].
 - eapply ArithmeticFactTransport.transport;[|exact left];repeat split;
   first[exact en|exact ek|eapply ArithmeticBinaryConstructors.binary_first;exact et|exact cast_left|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact right];repeat split;
   first[exact en|apply successor;exact ek|eapply ArithmeticBinaryConstructors.binary_second;exact et|exact cast_right|apply eq_reflexivity|exact tt].
Qed.

Definition retained (q:fs) x e t l A b h fee L H a c up al bl:=
 And(ArithmeticFusedRetainedLambda.fields(q 3)(q 2)Zero x t A b a c up)
 (And(Eq l(bind h fee al bl))
 (And(cp(q 4)(q 5)e Zero a al L)(And(cp(q 4)(q 5)e(Succ Zero)c bl H)
   (And(Le(Succ c)t)(Le(Succ bl)l))))).
Definition origin G (q:fs) x e t l A b h fee L H:=forall goal,
 (forall J f j,ext G J f->derives J(Eq(rn f t)(var j))->
  derives J(raw(rn f(q 2))(Succ(rn f(q 3)))Natural[j;Zero])->
  derives J(Eq(rn f x)(lam(rn f A)(rn f b)))->
  derives J(Eq(rn f e)(bind(rn f h)(rn f fee)(rn f L)(rn f H)))->
  derives J(rename_formula f goal))->
 (forall J f a c up al bl,ext G J f->
  derives J(retained(rr f q)(rn f x)(rn f e)(rn f t)(rn f l)(rn f A)(rn f b)
      (rn f h)(rn f fee)(rn f L)(rn f H)a c up al bl)->
  derives J(rename_formula f goal))->derives G goal.

Theorem at_slots G q (v:fs) A b h fee L H (models:derives G(valid q))(earlier:derives G(obs q beta v))
 (value:derives G(Eq(v 12)(lam A b)))(mark:derives G(Eq(v 13)(bind h fee L H))):
 origin G q(v 8)(v 10)(v 11)(v 17)A b h fee L H.
Proof.
 intros goal selected keep.
 pose(raw_model:=and_left _ _ _ (and_right _ _ _ models)).
 pose(mark_model:=and_right _ _ _ (and_right _ _ _ models)).
 pose(op:=and_right _ _ _ (and_right _ _ _ earlier)).
 assert(sub:derives G(raw(q 2)(Succ(q 3))Substitute[Zero;v 8;v 11;lam A b])).
 { eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ op)];repeat first[split|exact value|apply eq_reflexivity|exact tt]. }
 assert(stamp:derives G(cp(q 4)(q 5)(v 10)Zero(v 11)(v 17)(bind h fee L H))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ op)];repeat first[split|exact mark|apply eq_reflexivity|exact tt]. }
 eapply(ArithmeticRankedSelectionOrigin.classify G(q 3)(q 2)Zero(v 8)(v 11)A b goal raw_model sub).
 - intros J f j more et num ex. eapply(selected J f j more et num ex).
   pose proof(more _ raw_model)as raw1;rewrite ArithmeticCheckerFacts.model_rename in raw1.
   pose proof(more _ mark_model)as mdl;rewrite ArithmeticStampCopyProgram.model_rename in mdl.
   pose proof(more _ stamp)as cp0;unfold cp in cp0;rewrite ArithmeticCheckerFacts.fact_rename in cp0;cbn [map rename_term] in cp0;stamp_ren cp0.
   eapply(ArithmeticStampCopyViews.selected_variable J(rn f(q 5))(rn f(q 4))(rn f(q 3))(rn f(q 2))(rn f(q 3))(rn f(q 2))
    (rn f(v 10))Zero j(rn f(v 17))(bind(rn f h)(rn f fee)(rn f L)(rn f H))raw1 raw1 mdl);[|exact num].
   eapply ArithmeticFactTransport.transport;[|exact cp0];repeat first[split|exact et|apply eq_reflexivity|exact tt].
 - intros J f a c up more fields.
   pose proof(more _ mark_model)as mdl;rewrite ArithmeticStampCopyProgram.model_rename in mdl.
   pose proof(more _ stamp)as cp0;unfold cp in cp0;rewrite ArithmeticCheckerFacts.fact_rename in cp0;cbn [map rename_term] in cp0;stamp_ren cp0.
   assert(copy:derives J(cp(rn f(q 4))(rn f(q 5))(rn f(v 10))Zero(lam a c)(rn f(v 17))(bind(rn f h)(rn f fee)(rn f L)(rn f H)))).
   { eapply ArithmeticFactTransport.transport;[|exact cp0];repeat first[split|exact(and_left _ _ _ fields)|apply eq_reflexivity|exact tt]. }
   eapply(labels J(rn f(q 5))(rn f(q 4))(rn f(q 3))(rn f(q 2))(rn f(v 10))Zero a c(rn f(v 17))
    (rn f h)(rn f fee)(rn f L)(rn f H)_ mdl copy).
   intros K z al bl lift old left right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof(lift _ fields)as both;rewrite ArithmeticFusedRetainedLambda.fields_ren in both.
   unfold rr in *;cbn [rename_term] in both,left,right;repeat rewrite rename_term_comp in both;repeat rewrite rename_term_comp in old;
   repeat rewrite rename_term_comp in left;repeat rewrite rename_term_comp in right.
   eapply(keep K (fun i=>z(f i))(rn z a)(rn z c)(rn z up)al bl(ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ more lift)).
   apply and_intro;[exact both|apply and_intro;[exact old|apply and_intro;[exact left|apply and_intro;[exact right|apply and_intro]]]].
   + eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact(and_left _ _ _ both)|apply ArithmeticBinaryConstructors.second_bound].
   + eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact old|].
     eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Qed.

Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track. Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation arity:=ArithmeticLiftedPassProgram.arity.

Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation path:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation now:=ArithmeticDevelopedObservedNode.now.

Local Lemma observed_step G p n t l u a d g h
 (start:ArithmeticDevelopedOffsetInduction.bounds G p n t l)(edge:derives G(ArithmeticLiftedPassRows.edge p n t l u a))
 (out:derives G(ArithmeticRankedRedexCases.entry(ArithmeticUniformRankedNodes.pars p)d n u a g h)):
 derives G(path p(key n t l)(key n u a)).
Proof.
 destruct start as [[bn bt]bl].
 pose(v:=fun i=>match i with 0=>n|1=>t|2=>l|4=>u|5=>a|_=>Zero end).
 assert(room:ArithmeticDevelopedQueryPath.room G p v).
 { intros [|[|[|[|[|[|i]]]]]] small; cbn [v];first[assumption|apply ArithmeticOrderDeductions.zero|
   exact(ArithmeticRankedCompactRows.field G _ d n u a g h 2 out)|exact(ArithmeticRankedCompactRows.field G _ d n u a g h 3 out)]. }
 exact(ArithmeticDevelopedQueryPath.one G p v false room(and_intro _ _ _ edge(ArithmeticDevelopedObservedNode.at_entry _ _ _ _ _ _ _ _ out))).
Qed.

Definition located G X Z P w a p (q:fs) f x W n t l A B mu head fee left right goal:=
 forall J h v,ext G J h->
 (forall i,i<arity beta->derives J(Le(v i)(rn h(q 0))))->
 derives J(Eq(v 0)(rn h n))->derives J(Eq(app(v 1)(v 2))(rn h t))->
 derives J(Eq(tag(v 5)(v 3)(v 4))(rn h l))->
 derives J(Eq(v 12)(lam(rn h A)(rn h B)))->derives J(Eq(v 13)(rn h mu))->
 derives J(obs(rr h q)beta v)->
 (forall N k,ext J N k->origin N(rr k(rr h q))(rn k(v 8))(rn k(v 10))(rn k(v 11))(rn k(v 17))
   (rn k(rn h A))(rn k(rn h B))(rn k(rn h head))(rn k(rn h fee))(rn k(rn h left))(rn k(rn h right)))->
 ArithmeticDevelopedEnclosingCallerLink.children J(rx h X)(rn h Z)(rp h P)(rr h w)(rr h a)(rr h p)(rn h f)(rn h x)(rn h W)(rn h n)v(rename_formula h goal).

Theorem at_caller G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol
 f x y W label raw old g h goal
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol)
 (n:=s 1)(ad:=addr n a)
 (node:derives G(reg X Z P w ad(app(app f x)y)label raw old W g h))
 (past:track G p(ad 4)raw old n(ArithmeticUniformSweepBetaSource.app s)(ArithmeticUniformSweepBetaSource.label s))
 (go:forall J z o uf ux bl br,ext G J z->
  derives J(orig(rx z X)(rn z(ad 0))(rn z(ad 1))(app(rn z f)(rn z x))(rn z y)(rn z W)o)->
  derives J(reg(rx z X)(rn z Z)(rp z P)(rr z w)(rr z ad)(app(rn z f)(rn z x))(o 10)uf bl(pi(o 0)(o 1))(o 9)(o 11))->
  derives J(reg(rx z X)(rn z Z)(rp z P)(rr z w)(rr z ad)(rn z y)(o 12)ux br(o 0)(o 3)(o 13))->
  track J(rr z p)(rn z(ad 4))uf bl(rn z n)(rn z(s 2))(rn z(s 4))->
  track J(rr z p)(rn z(ad 4))ux br(rn z n)(rn z(s 3))(rn z(s 5))->
  derives J(path(rr z p)(key(rn z(ad 4))uf bl)(key(rn z n)(lam(rn z(r 2))(rn z(r 3)))(rn z(r 4))))->
  derives J(now(rr z p)(Succ(rn z n))(rn z(r 3))(rn z(r 11)))->
  located J(rx z X)(rn z Z)(rp z P)(rr z w)(rr z ad)(rr z p)(rr z(grid p))
   (rn z f)(rn z x)(pi(o 0)(o 1))(rn z n)(rn z(s 2))(rn z(s 4))(rn z(r 2))(rn z(r 3))(rn z(r 4))(rn z(s 6))(rn z(r 14))(rn z(r 10))(rn z(r 11))(rename_formula z goal)):
 derives G goal.
Proof.
 pose(parent:=ArithmeticDevelopedEnclosingCalleeEdge.registered event).
 pose(models:=ArithmeticDevelopedEnclosingCalleeEdge.observers G parent).
 pose(header:=and_left _ _ _ (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ (ArithmeticDevelopedEnclosingCalleeEdge.frame parent))).
 assert(header0:derives G(Eq(r 4)(bind(s 6)(r 14)(r 10)(r 11))))by exact header.
 assert(valid0:derives G(valid(grid p)))by exact models.
 pose(fr:=ArithmeticDevelopedEnclosingCalleeEdge.frame parent).
 pose(pass:=and_left _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticDevelopedEnclosingCalleeEdge.sons parent))).
 pose(output:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.left _ _ _ _ _ _ _ fr))).
 pose(start:=ArithmeticDevelopedPrefixSweep.left_bounds G p n(s 2)(s 3)(s 10)(s 4)(s 5)(snd(fst past))).
 pose(step:=observed_step G p n(s 2)(s 4)(lam(r 2)(r 3))(r 4)d(s 6)(r 5)start pass output).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ view)))).
 pose(body_node:=ArithmeticDevelopedObservedNode.at_entry G p d(Succ n)(r 3)(r 11)(r 13)(r 16)body).
 eapply(ArithmeticDevelopedEnclosingCallerLink.at_caller G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol f x y W label raw old g h goal event node past).
 intros J z o uf ux bl br more caller op arg fp xp.
 intros M j v later fits dep et el eu ea parts.
 pose proof(more _ header0)as header1;cbn[rename_formula]in header1;stamp_ren header1.
 pose proof(later _ header1)as header2;cbn[rename_formula]in header2;rewrite !ArithmeticCallSyntax.pair_rename in header2.
 pose proof(more _ valid0)as bank;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in bank.
 pose proof(later _ bank)as bank1;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in bank1.
 pose proof(more _ step)as last;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticBinaryConstructors.binary_rename in last.
 pose(full:=ArithmeticFusedPathClosure.compose _ _ _ _ _ _ (ArithmeticDevelopedOffsetPrefix.forget _ _ _ _ (snd fp))last).
 pose proof(more _ body_node)as at_body;rewrite ArithmeticDevelopedObservedNode.now_ren in at_body.
 eapply(go J z o uf ux bl br more caller op arg fp xp full at_body M j v later fits dep et el eu ea parts).
 intros N k next. pose(label0:=transitivity _ _ _ _ ea header2).
 pose proof(next _ parts)as action;rewrite ArithmeticLiftedPassFunctionality.observations_ren in action.
 pose proof(next _ bank1)as models1;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in models1.
 pose proof(next _ eu)as value;cbn[rename_formula]in value;rewrite ArithmeticBinaryConstructors.binary_rename in value.
 pose proof(next _ label0)as marked;cbn[rename_formula]in marked;rewrite !ArithmeticCallSyntax.pair_rename in marked.
 exact(at_slots N _ (rr k v) _ _ _ _ _ _ models1 action value marked).
Qed.
(** Consume the retained predecessor on the enclosing firing. The argument
    evidence is at its original depth. The verified raw shift constructs the
    rank row for the lifted operand consumed at cutoff one. *)
Theorem at_retained G (parent:ArithmeticDevelopedEnclosingCalleeEdge.physical G) q x e t l a c up al bl
 w P R d g flag S N i j
 (p:=ArithmeticDevelopedEnclosingCalleeEdge.obs parent)(s:=ArithmeticDevelopedEnclosingCalleeEdge.before parent)
 (r:=ArithmeticDevelopedEnclosingCalleeEdge.after parent)(n:=s 1)(cost:=ArithmeticDevelopedEnclosingCalleeEdge.price parent)
 (box:=ArithmeticOccurrenceCopyCarrier.fields(q 3)(q 2)(q 5)(q 4))
 (tables:derives G(valid q))
 (packet:derives G(retained q x e t l(r 2)(r 3)(s 6)(r 14)(r 10)(r 11)a c up al bl))
 (arg:ArithmeticDevelopedEnclosingRetainedLift.argument G w P R d n x e g flag)
 (guard:derives G(ArithmeticSelectedStampProgram.selected(p 9)(ArithmeticUniformStampObservers.guard_size p)(Succ(Succ n))(Succ Zero)c bl g))
 (rank:derives G(ArithmeticRankedRedexCases.model_at S))
 (prior:derives G(ArithmeticFusedOccurrenceCopyInterface.reading S N c bl i j)):
 derives G(ArithmeticFusedOccurrenceCopyInterface.reading(ArithmeticUniformRankedNodes.pars p)n(r 9)(ArithmeticDevelopedEnclosingCalleeEdge.label parent)i j).
Proof.
 pose(fr:=ArithmeticDevelopedEnclosingCalleeEdge.frame parent).
 pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(view:=ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr).
 pose(post:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ view))).
 assert(machine:derives G(ArithmeticOccurrenceCopyDescent.models box))by exact(and_right _ _ _ tables).
 pose(raws:=and_left _ _ _ packet).
 pose(ops:=and_right _ _ _ (and_right _ _ _ packet)).
 assert(shift:derives G(ArithmeticOccurrenceBinderAction.raised box x up))by exact(and_left _ _ _ (and_right _ _ _ raws)).
 assert(image:derives G(ArithmeticOccurrenceCopyDescent.move box(Succ Zero)up e c bl(r 3)(r 11))).
 { apply and_intro;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ raws)))|exact(and_left _ _ _ (and_right _ _ _ ops))]. }
 eapply(ArithmeticDevelopedEnclosingCalleeEdge.contract G parent(ArithmeticUniformRankedNodes.pars p)(Succ n)i j).
 - exact(and_left _ _ _ (and_right _ _ _ bank)).
 - eapply(ArithmeticDevelopedEnclosingRetainedLift.raised G w P R d n x e g flag box up _ arg machine shift).
   intros J f width syntax table more raised;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
   pose proof(more _ machine)as machine1;rewrite ArithmeticOccurrenceCopyDescent.models_ren in machine1.
   pose proof(more _ bank)as bank1;rewrite ArithmeticUniformStampObservers.models_ren in bank1.
   pose proof(more _ image)as copy1;rewrite ArithmeticOccurrenceCopyDescent.move_ren in copy1.
   pose proof(more _ prior)as paid;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren in paid.
   pose proof(more _ guard)as selected;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in selected.
   pose proof(more _ post)as target;rewrite ArithmeticUniformStampObservers.row_ren in target.
   eapply(ArithmeticDevelopedEnclosingRetainedLift.at_copy J _ width syntax(rn f d)(Succ(rn f n))(rn f up)(rn f e)(rn f g)(rn f flag)
    (rr f box)(rr f p)(Succ Zero)(Succ(Succ(rn f n)))(rr f S)(rn f N)(rn f c)(rn f bl)(rn f i)(rn f j)
    (rr f p)(rn f cost)(Succ(rn f n))(rn f(r 3))(rn f(r 11))(rn f(r 13))(rn f(r 16))).
   + exact raised.
   + exact machine1.
   + exact bank1.
   + exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more rank).
   + exact bank1.
   + exact paid.
   + exact copy1.
   + exact selected.
   + exact target.
Qed.
End ArithmeticDevelopedEnclosingBodyOrigin.
Print Assumptions ArithmeticDevelopedEnclosingBodyOrigin.at_slots.
Print Assumptions ArithmeticDevelopedEnclosingBodyOrigin.at_caller.
Print Assumptions ArithmeticDevelopedEnclosingBodyOrigin.at_retained.
