(** The children of the earlier application are checked in the same raw
    observer as the enclosing firing. The selected substitution returns its
    right child with its mark, so the enclosing rank funds that child's
    actual pass, including when its input changes to a lambda. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticFactTransport ArithmeticSelectedStampWitness
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticOffsetSubstitutionSetup
 ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedEnclosingCalleeEdge
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedEnclosingCallerLink ArithmeticDevelopedEnclosingBodyOrigin
 ArithmeticOriginalApplicationOccurrences ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource
 ArithmeticUniformSweepInduction ArithmeticUniformSweepProvenance ArithmeticUniformStampObservers ArithmeticUniformRankedNodes
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedOccurrenceInduction
 ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassStorage ArithmeticLiftedPassAgreementEffects
 ArithmeticFusedOccurrenceCopyInterface ArithmeticSelectedStampProgram ArithmeticLiftedPassFunctionality ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant
 ArithmeticParallelPassObservation ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement ArithmeticParallelPassViewSyntax
 ArithmeticFusedSymbolicSweepErasure ArithmeticDiscreteOrder ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedObservedNode ArithmeticDevelopedOffsetApplication ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedQueryPath ArithmeticFusedPathClosure
 ArithmeticCallSyntax ArithmeticDomainSyntax ArithmeticDevelopedOffsetInduction ArithmeticLiftedPassConstructors.
Module ArithmeticDevelopedEnclosingCallerChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation fs:=(nat->term).
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields. Local Abbreviation bet:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation parts:=ArithmeticLiftedPassCases.observations. Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs. Local Abbreviation scope:=ArithmeticUniformSweepInduction.scope.
Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation path:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation addr:=ArithmeticDevelopedPhysicalQueryMotive.address.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption|apply symmetry;assumption].

Definition endpoints p q (v:fs):=
 And(obs q(v 0)(v 1)(lam(v 7)(v 11)))
 (And(obs q(v 0)(v 2)(v 8))
 (And(scope p(v 0)(v 8))(scope p(Succ(v 0))(v 11)))).

Local Lemma output G q n t x y (e:derives G(Eq x y))(o:derives G(obs q n t x)):
 derives G(obs q n t y).
Proof.
 eapply or_elim;[exact o| |apply or_right;eapply ArithmeticFactTransport.transport;[|apply here];repeat first[split|apply eq_reflexivity|apply under;exact e|exact tt]].
 apply or_left, and_intro;[eapply and_left;apply here|eapply transitivity;[eapply and_right;apply here|apply under;exact e]].
Qed.

Lemma at_children G p q b d (v:fs) u
 (sup:derives G(ArithmeticUniformSweepSite.supplied p q d))
 (model:derives G(valid b))(children:derives G(parts b bet v))
 (sc:derives G(scope p(v 0)(app(v 1)(v 2))))(parent:derives G(obs q(v 0)(app(v 1)(v 2))u)):
 derives G(endpoints p q v).
Proof.
 pose(frame:=and_left _ _ _ (and_right _ _ _ sup)).
 pose(syntax:=and_left _ _ _ (and_left _ _ _ sup)).
 pose(both:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _ syntax sc).
 assert(ready:derives G(ArithmeticFusedSymbolicSweepErasure.prepared b q))
  by exact(and_intro _ _ _ (and_left _ _ _ model)(and_intro _ _ _ (and_left _ _ _ (and_right _ _ _ model))frame)).
 eapply(ArithmeticParallelPassNodeAgreement.open_view G q ArithmeticBinaryConstructors.AppNode(v 0)(v 1)(v 2)u);
 [exact(ArithmeticParallelPassNodeView.node G q ArithmeticBinaryConstructors.AppNode(v 0)(v 1)(v 2)u frame parent)|].
 intros J f more x y view.
 pose proof(more _ ready)as ready1;rewrite ArithmeticFusedSymbolicSweepErasure.prepared_ren in ready1.
 pose proof(more _ children)as step;rewrite ArithmeticLiftedPassFunctionality.observations_ren in step.
 pose proof(more _ sup)as limits;rewrite ArithmeticUniformSweepSite.supplied_ren in limits.
 pose proof(more _ both)as pair;cbn[rename_formula] in pair;rewrite !ArithmeticCheckerFacts.fact_rename in pair.
 pose(left:=and_left _ _ _ view);pose(right:=and_left _ _ _ (and_right _ _ _ view)).
 pose(el:=ArithmeticFusedSymbolicSweepErasure.agree J(rr f b)(rr f q)(rn f(v 0))(rn f(v 1))(rn f(v 3))
  (lam(rn f(v 7))(rn f(v 11)))(ArithmeticRankedRedexProgram.binder_stamp(rn f(v 14))(rn f(v 15))(rn f(v 16))(rn f(v 17)))x ready1(and_left _ _ _ step)left).
 pose(er:=ArithmeticFusedSymbolicSweepErasure.agree J(rr f b)(rr f q)(rn f(v 0))(rn f(v 2))(rn f(v 4))
  (rn f(v 8))(rn f(v 10))y ready1(and_left _ _ _ (and_right _ _ _ step))right).
 pose(l:=output _ _ _ _ _ _ (symmetry _ _ _ el)left);pose(r:=output _ _ _ _ _ _ (symmetry _ _ _ er)right).
 pose(sl:=ArithmeticUniformSweepSite.destination _ _ _ _ _ _ _ limits(and_left _ _ _ pair)l).
 pose(sr:=ArithmeticUniformSweepSite.destination _ _ _ _ _ _ _ limits(and_right _ _ _ pair)r).
 pose(body:=ArithmeticScopeViews.node_children J ArithmeticBinaryConstructors.LamNode _ _ _ _ _
  (and_left _ _ _ (and_left _ _ _ limits))sl).
 unfold endpoints,scope;cbn[rename_formula];rewrite !ArithmeticParallelPassObservation.obs_rename,
  ArithmeticBinaryConstructors.binary_rename,!ArithmeticCheckerFacts.fact_rename.
 exact(and_intro _ _ _ l(and_intro _ _ _ r(and_intro _ _ _ sr(and_right _ _ _ body)))).
Qed.

(** Only the enclosing output row is used here. The input of the right
    child's decorated sweep is the end of its own registered offset path. *)
Lemma selected_path G p n0 t l n x a y b A B mu d g flag
 (prefix:track G p n0 t l n x a)(edge:derives G(ArithmeticLiftedPassRows.edge p n x a y b))
 (row:derives G(rank(pars p)d n(lam A B)mu g flag)):
 derives G(Imp(And(Eq y(lam A B))(Eq b mu))(path p(key n0 t l)(key n(lam A B)mu))).
Proof.
 apply imp_intro. destruct prefix as [[start [[bn bt]ba]]past].
 pose(H:=here G (And(Eq y(lam A B))(Eq b mu))).
 pose(s:=fun i=>match i with 0=>n|1=>x|2=>a|4=>lam A B|5=>mu|_=>Zero end).
 assert(room:ArithmeticDevelopedQueryPath.room (And(Eq y(lam A B))(Eq b mu)::G) p s).
 {intros [|[|[|[|[|[|i]]]]]] fit;cbn[s];apply under;first[assumption|apply ArithmeticOrderDeductions.zero|
  exact(ArithmeticRankedCompactRows.field G _ d n(lam A B)mu g flag 2 row)|
  exact(ArithmeticRankedCompactRows.field G _ d n(lam A B)mu g flag 3 row)]. }
 eapply ArithmeticFusedPathClosure.compose;[apply under;exact(ArithmeticDevelopedOffsetPrefix.forget _ _ _ _ past)|].
 eapply(ArithmeticDevelopedQueryPath.one _ p s false room);apply and_intro.
 - unfold ArithmeticLiftedPassRows.edge; eapply ArithmeticFactTransport.transport;[|apply under;exact edge];
   repeat first[split|apply eq_reflexivity|exact(and_left _ _ _ H)|exact(and_right _ _ _ H)|exact tt].
 - apply under;exact(ArithmeticDevelopedObservedNode.at_entry G p d n(lam A B)mu g flag row).
Qed.

Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation kept:=ArithmeticDevelopedEnclosingBodyOrigin.retained.
Local Abbreviation origin:=ArithmeticDevelopedEnclosingBodyOrigin.origin.
Local Abbreviation raw:=ArithmeticCheckerFacts.fact.

Definition choice G p (b:fs) n0 arg lab n x e t l A B hd fee L H:=forall goal,
 (forall J h i, ext G J h->derives J(Eq(rn h t)(unary TVar i))->
  derives J(raw(rn h(b 2))(Succ(rn h(b 3)))Natural[i;Zero])->
  derives J(Eq(rn h x)(lam(rn h A)(rn h B)))->
  derives J(Eq(rn h e)(bind(rn h hd)(rn h fee)(rn h L)(rn h H)))->
  derives J(path(rr h p)(key(rn h n0)(rn h arg)(rn h lab))
    (key(rn h n)(lam(rn h A)(rn h B))(bind(rn h hd)(rn h fee)(rn h L)(rn h H))))->
  derives J(rename_formula h goal))->
 (forall J h a c up al bl,ext G J h->
  derives J(kept(rr h b)(rn h x)(rn h e)(rn h t)(rn h l)(rn h A)(rn h B)
   (rn h hd)(rn h fee)(rn h L)(rn h H)a c up al bl)->derives J(rename_formula h goal))->derives G goal.

Local Lemma specialize_choice G p b n0 u l0 n x e t l A B hd fee L H
 (from:origin G b x e t l A B hd fee L H)
 (placed:derives G(Imp(And(Eq x(lam A B))(Eq e(bind hd fee L H)))
  (path p(key n0 u l0)(key n(lam A B)(bind hd fee L H))))):
 choice G p b n0 u l0 n x e t l A B hd fee L H.
Proof.
 intros goal take keep;eapply(from goal);[|exact keep].
 intros J h i m et zero ex el;eapply(take J h i m et zero ex el).
 pose proof(m _ placed)as route;cbn[rename_formula]in route;
 rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren,
 !ArithmeticBinaryConstructors.binary_rename in route;unfold bind in route;rewrite !ArithmeticCallSyntax.pair_rename in route.
 exact(imp_elim _ _ _ route(and_intro _ _ _ ex el)).
Qed.

(** All fields below are available before comparing either of the earlier
    children's marked outputs. In particular the enclosing rank row comes
    from the real parent frame. *)
Record input G p q d n t A B hd fee L H flag:Type:=Input {
 supplied:derives G(ArithmeticUniformSweepSite.supplied p q d);
 scoped:derives G(scope p n t);
 observed:derives G(obs q n t(lam A B));
 ranked:derives G(rank(pars p)d n(lam A B)(bind hd fee L H)hd flag)
}.
Local Lemma input_later G p q d n t A B hd fee L H flag J f (more:ext G J f)(i:input G p q d n t A B hd fee L H flag):
 input J(rr f p)(rr f q)(rn f d)(rn f n)(rn f t)(rn f A)(rn f B)(rn f hd)(rn f fee)(rn f L)(rn f H)(rn f flag).
Proof.
 destruct i as [sup sc op row];constructor.
 - pose proof(more _ sup)as a;rewrite ArithmeticUniformSweepSite.supplied_ren in a;exact a.
 - pose proof(more _ sc)as a;unfold scope in a;rewrite ArithmeticCheckerFacts.fact_rename in a;exact a.
 - pose proof(more _ op)as a;rewrite ArithmeticParallelPassObservation.obs_rename,ArithmeticBinaryConstructors.binary_rename in a;exact a.
 - pose proof(more _ row)as a;unfold rank in a;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in a;
   cbn [pars] in a;unfold bind in a;rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticUniformStampObservers.rank_ren in a;exact a.
Qed.

Local Abbreviation now:=ArithmeticDevelopedObservedNode.now.
Local Lemma row_later G p d n t l g h J f (m:ext G J f)(r:derives G(rank(pars p)d n t l g h)):
 derives J(rank(pars(rr f p))(rn f d)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)).
Proof.
 pose proof(m _ r)as later;unfold rank in later;rewrite ArithmeticRankedRedexProgram.fact_rename in later;
 cbn [pars] in later;rewrite ArithmeticUniformStampObservers.rank_ren in later;exact later.
Qed.

Definition from_children G X Z P w (a p q b:fs) f x W n (v:fs) A B hd fee L H goal:=
 forall J k o uf ux lf lx, ext G J k->
 derives J(orig(rx k X)(rn k(a 0))(rn k(a 1))(rn k f)(rn k x)(rn k W)o)->
 derives J(reg(rx k X)(rn k Z)(rp k P)(rr k w)(rr k a)(rn k f)(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11))->
 derives J(reg(rx k X)(rn k Z)(rp k P)(rr k w)(rr k a)(rn k x)(o 12)ux lx(o 0)(o 3)(o 13))->
 track J(rr k p)(rn k(a 4))uf lf(rn k n)(rn k(v 1))(rn k(v 3))->
 track J(rr k p)(rn k(a 4))ux lx(rn k n)(rn k(v 2))(rn k(v 4))->
 derives J(And(now(rr k p)(rn k(v 0))(rn k(v 1))(rn k(v 3)))
   (now(rr k p)(rn k(v 0))(rn k(v 2))(rn k(v 4))))->
 derives J(endpoints(rr k p)(rr k q)(rr k v))->
 choice J(rr k p)(rr k b)(rn k(a 4))ux lx(rn k n)(rn k(v 8))(rn k(v 10))(rn k(v 11))(rn k(v 17))
   (rn k A)(rn k B)(rn k hd)(rn k fee)(rn k L)(rn k H)->
 derives J(rename_formula k goal).

Definition located G X Z P w a p (q b:fs) f x W n t l A B mu hd fee L H goal:=
 forall J j v,ext G J j->
 (forall i,i<ArithmeticLiftedPassProgram.arity bet->derives J(Le(v i)(rn j(b 0))))->
 derives J(Eq(v 0)(rn j n))->derives J(Eq(app(v 1)(v 2))(rn j t))->
 derives J(Eq(tag(v 5)(v 3)(v 4))(rn j l))->
 derives J(Eq(v 12)(lam(rn j A)(rn j B)))->derives J(Eq(v 13)(rn j mu))->
 derives J(parts(rr j b)bet v)->
 from_children J(rx j X)(rn j Z)(rp j P)(rr j w)(rr j a)(rr j p)(rr j q)(rr j b)
 (rn j f)(rn j x)(rn j W)(rn j n)v(rn j A)(rn j B)(rn j hd)(rn j fee)(rn j L)(rn j H)(rename_formula j goal).

Theorem at_caller G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol
 f x y W label raw0 old g h goal
 (event:ArithmeticDevelopedPhysicalCopyRules.firing G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol)
 (n:=s 1)(ad:=addr n a)
 (node:derives G(reg X Z P w ad(app(app f x)y)label raw0 old W g h))
 (past:track G p(ad 4)raw0 old n(ArithmeticUniformSweepBetaSource.app s)(ArithmeticUniformSweepBetaSource.label s))
 (use:forall J z o,ext G J z->
   derives J(orig(rx z X)(rn z(ad 0))(rn z(ad 1))(app(rn z f)(rn z x))(rn z y)(rn z W)o)->
   located J(rx z X)(rn z Z)(rp z P)(rr z w)(rr z ad)(rr z p)(rr z q)(rr z(grid p))
   (rn z f)(rn z x)(pi(o 0)(o 1))(rn z n)(rn z(s 2))(rn z(s 4))(rn z(r 2))(rn z(r 3))(rn z(r 4))
   (rn z(s 6))(rn z(r 14))(rn z(r 10))(rn z(r 11))(rename_formula z goal)):
 derives G goal.
Proof.
 pose(parent:=ArithmeticDevelopedEnclosingCalleeEdge.registered event).
 pose(site:=ArithmeticDevelopedEnclosingCalleeEdge.site parent).
 pose(fr:=ArithmeticDevelopedEnclosingCalleeEdge.frame parent).
 pose(sup:=ArithmeticUniformSweepSite.supplied0 site).
 pose(input_flag:=ArithmeticRankedRedexCases.first_flag(ArithmeticRankedRedexProgram.Application kind)s).
 assert(ini:derives G(rank(pars p)(s 0)n(s 2)(s 4)(s 6)input_flag))
   by exact(fst(ArithmeticUniformSweepSite.checked site)).
 pose(valid0:=ArithmeticDevelopedEnclosingCalleeEdge.observers G parent).
 pose(link:=and_right _ _ _ (and_right _ _ _ (ArithmeticDevelopedEnclosingCalleeEdge.links parent))).
 pose(sco:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode _ _ _ _ _
   (and_left _ _ _ (and_left _ _ _ sup))(ArithmeticUniformSweepSite.source_scoped site)).
 pose(header:=and_left _ _ _ (ArithmeticUniformSweepBetaSource.returned _ _ _ _ _ _ _ fr)).
 assert(env:input G p q d n(s 2)(r 2)(r 3)(s 6)(r 14)(r 10)(r 11)(r 5)).
 {constructor;[exact sup|exact(and_left _ _ _ sco)|exact(and_left _ _ _ link)|].
  eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.left _ _ _ _ _ _ _ fr)))];
   repeat first[split|apply eq_reflexivity|exact header|exact tt]. }
 eapply(ArithmeticDevelopedEnclosingBodyOrigin.at_caller G X Z P w K Y a D I U V C oh th F T R budget room ctrl p q d kind s r F0 cp mark flag Q Pol
  f x y W label raw0 old g h goal event node past).
 intros J z o uf ux bl br more outer op arg fp xp history body M j v later fits dep et el eu ea steps classify.
 intros N k c cf cx fl cl lift child fn operand ft xt.
 pose(i1:=input_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ more env).
 pose(i2:=input_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ later i1).
 destruct i2 as [sup2 sc2 seen2 out2].
 pose proof(more _ valid0)as valid1;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in valid1.
 pose proof(later _ valid1)as valid2;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in valid2.
 assert(ins:derives M(scope(rr j(rr z p))(v 0)(app(v 1)(v 2)))).
 {eapply ArithmeticFactTransport.transport;[|exact sc2];eqs. }
 pose(raw1:=ArithmeticParallelPassNodeAgreement.input _ _ _ _ _ _ (symmetry _ _ _ et)seen2).
 pose(raw2:=ArithmeticFusedSymbolicSweepErasure.depth_at _ _ _ _ _ _ (symmetry _ _ _ dep)raw1).
 pose(old1:=row_later _ _ _ _ _ _ _ _ _ _ more ini).
 pose(old2:=row_later _ _ _ _ _ _ _ _ _ _ later old1).
 assert(before:derives M(rank(pars(rr j(rr z p)))(rn j(rn z(s 0)))(v 0)(app(v 1)(v 2))
   (tag(v 5)(v 3)(v 4))(rn j(rn z(s 6)))(rn j(rn z input_flag)))).
 {eapply ArithmeticFactTransport.transport;[|exact old2];eqs. }
 pose(first_rows:=ArithmeticDevelopedOffsetApplication.observed_row M _ _ _ _ _ _ _ _ _ _
   (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ sup2)))before).
 pose(ends:=at_children M _ _ _ _ v _ sup2 valid2 steps ins raw2).
 eapply(use J z o more outer M j v later fits dep et el eu ea steps N k c cf cx fl cl lift child fn operand ft xt).
 - pose proof(lift _ first_rows)as before1;cbn [rename_formula] in before1;rewrite !ArithmeticDevelopedObservedNode.now_ren in before1;exact before1.
 - pose proof(lift _ ends)as a0;unfold endpoints,scope in a0;cbn[rename_formula]in a0;
   rewrite !ArithmeticParallelPassObservation.obs_rename,ArithmeticBinaryConstructors.binary_rename,!ArithmeticCheckerFacts.fact_rename in a0;exact a0.
 - eapply specialize_choice;[exact(classify N k lift)|].
   pose proof(lift _ out2)as row;unfold rank in row;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in row;
    cbn [pars] in row;unfold bind in row;rewrite !ArithmeticCallSyntax.pair_rename,ArithmeticUniformStampObservers.rank_ren in row.
   pose proof(lift _ (and_left _ _ _ (and_right _ _ _ steps)))as edge;
   change(derives N(rename_formula k(ArithmeticLiftedPassConstructors.seen(rr j(rr z(grid p)))(v 0)(v 2)(v 4)(v 8)(v 10))))in edge;
   rewrite ArithmeticLiftedPassFunctionality.seen_ren in edge.
   change(derives N(ArithmeticLiftedPassProgram.fact(rn k(rn j(rn z(p 14))))
     (rn k(rn j(rn z(ArithmeticLiftedPassStorage.size p(p 11)))))
     (rn k(v 0))(rn k(v 2))(rn k(v 4))(rn k(v 8))(rn k(v 10))))in edge;
    rewrite !ArithmeticLiftedPassStorage.size_ren in edge.
   eapply(selected_path N(rr k(rr j(rr z p))) _ _ _ _ _ _ (rn k(v 8))(rn k(v 10)) _ _ _
    (rn k(rn j(rn z d)))(rn k(rn j(rn z(s 6))))(rn k(rn j(rn z(r 5)))) xt).
   + eapply ArithmeticFactTransport.transport;[|exact edge];repeat first[split|apply eq_reflexivity|exact(lift _ dep)|exact tt].
   + exact row.
Qed.
(** On the retained branch the raw expense and the checker for the operand
    are already supplied at the previous beta. Only its post-sweep rank
    entry, the cutoff-one guard and the prior two reads are consumed here. *)
Theorem retained_read G (parent:ArithmeticDevelopedEnclosingCalleeEdge.physical G) (v:fs) a c up al bl
 d g flag S N i j
 (p:=ArithmeticDevelopedEnclosingCalleeEdge.obs parent)(q:=ArithmeticDevelopedEnclosingCalleeEdge.family parent)
 (s:=ArithmeticDevelopedEnclosingCalleeEdge.before parent)(r:=ArithmeticDevelopedEnclosingCalleeEdge.after parent)(n:=s 1)
 (dep:derives G(Eq(v 0)n))(known:derives G(endpoints p q v))
 (packet:derives G(kept(grid p)(v 8)(v 10)(v 11)(v 17)(r 2)(r 3)(s 6)(r 14)(r 10)(r 11)a c up al bl))
 (row:derives G(rank(pars p)d n(v 8)(v 10)g flag))
 (guard:derives G(ArithmeticSelectedStampProgram.selected(p 9)(ArithmeticUniformStampObservers.guard_size p)(Succ(Succ n))(Succ Zero)c bl g))
 (rank_model:derives G(ArithmeticRankedRedexCases.model_at S))(prior:derives G(ArithmeticFusedOccurrenceCopyInterface.reading S N c bl i j)):
 derives G(ArithmeticFusedOccurrenceCopyInterface.reading(pars p)n(r 9)(ArithmeticDevelopedEnclosingCalleeEdge.label parent)i j).
Proof.
 pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ (ArithmeticDevelopedEnclosingCalleeEdge.frame parent)).
 eapply(ArithmeticDevelopedEnclosingBodyOrigin.at_retained G parent(grid p)(v 8)(v 10)(v 11)(v 17)a c up al bl
  (pars p)(p 1)(p 3)d g flag S N i j (ArithmeticDevelopedEnclosingCalleeEdge.observers G parent)packet);
 [|exact guard|exact rank_model|exact prior].
 constructor;[exact(and_left _ _ _ (and_right _ _ _ bank))|exact row|exact(and_left _ _ _ bank)|].
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ known)))];eqs.
Qed.
(** Compare the budgets actually supplied by the retained transition. *)
Theorem retained_bounds G p q (v:fs) A B hd fee L H a c up al bl
 (models:derives G(ArithmeticUniformStampObservers.models p))
 (limits:forall i,i<ArithmeticLiftedPassProgram.arity bet->derives G(Le(v i)((grid p)0)))
 (known:derives G(endpoints p q v))
 (old:derives G(kept(grid p)(v 8)(v 10)(v 11)(v 17)A B hd fee L H a c up al bl)):
 derives G(And(scope p(Succ(Succ(v 0)))c)
   (And(Le c(p 1))(And(Le(v 8)(p 1))(And(Le(v 10)((grid p)0))(Le(Succ bl)((grid p)0)))))).
Proof.
 pose(arg:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ known))).
 pose(sc:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ known))).
 pose(tagged:=and_left _ _ _ (and_left _ _ _ old)).
 assert(body:derives G(scope p(Succ(v 0))(lam a c))).
 {eapply ArithmeticFactTransport.transport;[|exact sc];repeat first[split|apply eq_reflexivity|exact tagged|exact tt]. }
 pose(child:=and_right _ _ _ (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ _ _ _
  (and_left _ _ _ models)body)).
 apply and_intro;[exact child|apply and_intro].
 - exact(ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G(p 3)(Succ(p 1))Scope[Succ(Succ(v 0));c]1 child)).
 - apply and_intro;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G(p 3)(Succ(p 1))Scope[v 0;v 8]1 arg))|].
   apply and_intro;[apply(limits 10);cbv;lia|].
   eapply ArithmeticOrderDeductions.transitive;[|apply(limits 17);cbv;lia].
   exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old))))).
Qed.
End ArithmeticDevelopedEnclosingCallerChildren.
Print Assumptions ArithmeticDevelopedEnclosingCallerChildren.at_children.
Print Assumptions ArithmeticDevelopedEnclosingCallerChildren.selected_path.
Print Assumptions ArithmeticDevelopedEnclosingCallerChildren.at_caller.
Print Assumptions ArithmeticDevelopedEnclosingCallerChildren.retained_read.
Print Assumptions ArithmeticDevelopedEnclosingCallerChildren.retained_bounds.
