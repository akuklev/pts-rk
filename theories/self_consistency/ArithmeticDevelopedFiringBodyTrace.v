(** At a registered firing supply the original typed dependent body and
    the physical substitution and mark copy reached from that very body. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerProgram
 ArithmeticDevelopedCallerCopies ArithmeticDevelopedCallerFormation ArithmeticDevelopedVariableCall ArithmeticDevelopedSelectedBodyTrace ArithmeticDevelopedFirstSelectedBeta ArithmeticDevelopedFirstFiring ArithmeticDevelopedFiringAfterOffsets ArithmeticDevelopedFiringOperand
 ArithmeticDevelopedFiringOrigin ArithmeticDevelopedFiringDecrease ArithmeticDevelopedSourcePolicy ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction
 ArithmeticDevelopedSourceChecks ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedTypedMark ArithmeticHereditaryNormalSetup ArithmeticUniformStampObservers ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead ArithmeticFusedSelectedIndexedPosition ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup
 ArithmeticTypedProductGrades ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFiringBodyTrace.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pre:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation prices:=ArithmeticTypedProductGrades.bounds. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation trace:=ArithmeticDevelopedSelectedBodyTrace.observe. Local Abbreviation callback:=ArithmeticDevelopedFiringAfterOffsets.bounded_callback.
Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point. Local Abbreviation edge:=ArithmeticLiftedPassRows.edge. Local Abbreviation fields:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation suffix:=ArithmeticDevelopedFirstFiring.suffix.
Definition use_body G X Z P w D V p (s pass:nat->term) m A:=forall K f fn x C o uf ux bl br,mv G K f->
 derives K(original(rx f X)(rn f(s 0))(rn f(s 1))fn x C o)->derives K(pick(box(ren f w))(rn f(s 3))fn)->
 derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->derives K(prices(o 3)(o 5)(rn f(w 7)))->
 forall J h F aX L B y a,mv K J h->
 derives J(pre(ren h(ren f p))(key(rn h(rn f(s 4)))(rn h ux)(rn h br))(key(rn h(rn f m))aX B))->
 trace J(rx h(rx f X))(rn h(rn f Z))(rp h(rp f P))(ren h(ren f p))(ren h(ren f pass))(rn h(rn f(w 3)))(rn h(rn f D))(rn h(rn f(w 5)))(rn h(rn f V))(rn h(rn f(w 6)))
 (rn h(o 3))(rn h(o 5))(rn h(rn f(s 4)))(rn h(rn f(s 2)))(rn h uf)(rn h(rn f m))F L aX B y a(rename_formula h(rename_formula f A)).
Local Abbreviation depth:=ArithmeticDevelopedSourcePolicy.depth.
Definition purchase G X (s:nat->term) x C (o:nat->term) ar:=forall J f target,mv G J f->
 ArithmeticDevelopedCallerCopies.consume J(rx f X)(ren f s)(rn f x)(rn f C)(ren f o)(rn f ar)target->derives J target.
Definition prepared_purchase G X (s:nat->term) x C (o:nat->term) ar:=forall J f target,mv G J f->
 ArithmeticDevelopedCallerCopies.prepared J(rx f X)(ren f s)(rn f x)(rn f C)(ren f o)(rn f ar)target->derives J target.
Definition attach (full:bool) (receipt rest:Type):Type:=if full then receipt->rest else rest.
Definition paired_choices (prepared full:bool) G X Z P w D V p (s pass:nat->term) m A:=forall K f fn x C o uf ux bl br,mv G K f->
 derives K(original(rx f X)(rn f(s 0))(rn f(s 1))fn x C o)->derives K(pick(box(ren f w))(rn f(s 3))fn)->
 derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->derives K(prices(o 3)(o 5)(rn f(w 7)))->
 derives K(ArithmeticDevelopedCallerFormation.result(ArithmeticSelectedStampWitness.obs(rx f X))(rn f(s 0))(rn f(s 1))x(o 1)(o 6)(o 7)C(o 5))->derives K(Le(Succ(rn f(s 3)))(rn f(s 0)))->
 derives K(ArithmeticDevelopedFiringAfterOffsets.operand(rx f X)(rn f Z)(ren f w)(ren f s)x(o 0)(o 12)ux br)->
 attach full((if prepared then prepared_purchase else purchase) K(rx f X)(ren f s)x C o ux)(forall J h F aX L B y a,mv K J h->
 derives J(pre(ren h(ren f p))(key(rn h(rn f(s 4)))(rn h ux)(rn h br))(key(rn h(rn f m))aX B))->
 derives J(ArithmeticDevelopedVariableCall.retained(rn h x)(rn h(o 12))aX B)->
 trace J(rx h(rx f X))(rn h(rn f Z))(rp h(rp f P))(ren h(ren f p))(ren h(ren f pass))(rn h(rn f(w 3)))(rn h(rn f D))(rn h(rn f(w 5)))(rn h(rn f V))(rn h(rn f(w 6)))
 (rn h(o 3))(rn h(o 5))(rn h(rn f(s 4)))(rn h(rn f(s 2)))(rn h uf)(rn h(rn f m))F L aX B y a(rename_formula h(rename_formula f A))).
Definition paired_with:=paired_choices false.
Definition paired_body:=paired_with false.
Lemma at_prefix G X Z P w Q U D V T oh th p s pass m A
 (permission:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))
 (lambda:derives G(shape true(w 5)))(mp:derives G(ArithmeticUniformStampObservers.models p))(go:use_body G X Z P w D V p s pass m A):
 callback G X w p s pass m A.
Proof.
 intros K f fn x C o uf ux bl br ext orig selected et el pr J h F aX L B y a more start stop left right real.
 pose proof(ext _ permission)as granted;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in granted.
 pose proof(ext _ loc)as base;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in base.
 pose proof(ext _ lambda)as lam;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in lam.
 pose proof(ext _ mp)as model;rewrite ArithmeticUniformStampObservers.models_ren in model.
 eapply(ArithmeticDevelopedSelectedBodyTrace.at_caller J(rx h(rx f X))(rn h(rn f Z))(rp h(rp f P))(ren h(ren f w))(rn h(rn f Q))(rn h(rn f U))(rn h(rn f D))(rn h(rn f V))(rn h(rn f T))(rn h(rn f oh))(rn h(rn f th))
 (rn h(rn f(s 0)))(rn h(rn f(s 1)))(rn h(rn f(s 2)))(rn h(rn f(s 3)))(rn h(rn f(s 4)))(rn h(rn f(s 5)))(rn h fn)(rn h x)(rn h C)(ren h o)(rn h uf)(rn h bl)(ren h(ren f p))(ren h(ren f pass))
 (rn h(rn f m))F L aX B y a(rename_formula h(rename_formula f A)));
 [lift more granted ArithmeticDevelopedFiringDecrease.facts_ren|lift more base ArithmeticFusedSelectedIndexedPosition.anchor_ren|lift more orig ArithmeticOriginalApplicationOccurrences.origin_ren|
 lift more selected ArithmeticFusedOccurrenceCopyChoice.picked_ren|lift more lam ArithmeticFusedOccurrenceCopyHead.shape_ren|exact(more _ et)|exact(more _ el)|
 lift more model ArithmeticUniformStampObservers.models_ren|exact start|exact stop|exact left|exact real|exact(go K f fn x C o uf ux bl br ext orig selected et el pr J h F aX L B y a more right)].
Qed.
Lemma prefix_evidence (prepared full:bool) G X Z P w Q U D V T oh th p s pass m A
 (size:if full then derives G(depth w) else True)(permission:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))
 (lambda:derives G(shape true(w 5)))(mp:derives G(ArithmeticUniformStampObservers.models p))(go:paired_choices prepared full G X Z P w D V p s pass m A):
 ArithmeticDevelopedFiringAfterOffsets.signed_callback G X Z w p s pass m A.
Proof.
 intros K f fn x C o uf ux bl br ext orig selected et el pr pc bc arg J h F aX L B y a more start stop arg_start arg_stop left right real.
 pose proof(ext _ permission)as granted;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in granted.
 pose proof(ext _ loc)as base;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in base.
 pose proof(ext _ lambda)as lam;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in lam.
 pose proof(ext _ mp)as model;rewrite ArithmeticUniformStampObservers.models_ren in model.
 assert(check:derives K(ArithmeticHereditaryNormalSetup.conditions(ArithmeticSelectedStampWitness.obs(rx f X))))by(exact(and_left _ _ _ (and_right _ _ _ granted))).
 pose(model0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ granted)))).
 pose(copy:=ArithmeticDevelopedVariableCall.at_copy K(rx f X)(rn f Z)(ren f w)(ren f s)fn x C o ux br check
    (and_right _ _ _ (and_right _ _ _ model0))orig selected arg).
 pose(client:=go K f fn x C o uf ux bl br ext orig selected et el pr pc bc arg).
 pose(current:=ArithmeticDevelopedVariableCall.after_offsets J(ren h(ren f p))(rn h x)(rn h(o 12))(rn h(rn f(s 4)))(rn h ux)(rn h br)(rn h(rn f m))aX B arg_start arg_stop right ltac:(lift more copy ArithmeticDevelopedVariableCall.retained_ren)).
 eapply(ArithmeticDevelopedSelectedBodyTrace.at_caller J(rx h(rx f X))(rn h(rn f Z))(rp h(rp f P))(ren h(ren f w))(rn h(rn f Q))(rn h(rn f U))(rn h(rn f D))(rn h(rn f V))(rn h(rn f T))(rn h(rn f oh))(rn h(rn f th))
 (rn h(rn f(s 0)))(rn h(rn f(s 1)))(rn h(rn f(s 2)))(rn h(rn f(s 3)))(rn h(rn f(s 4)))(rn h(rn f(s 5)))(rn h fn)(rn h x)(rn h C)(ren h o)(rn h uf)(rn h bl)(ren h(ren f p))(ren h(ren f pass))
 (rn h(rn f m))F L aX B y a(rename_formula h(rename_formula f A)));
 [lift more granted ArithmeticDevelopedFiringDecrease.facts_ren|lift more base ArithmeticFusedSelectedIndexedPosition.anchor_ren|lift more orig ArithmeticOriginalApplicationOccurrences.origin_ren|
 lift more selected ArithmeticFusedOccurrenceCopyChoice.picked_ren|lift more lam ArithmeticFusedOccurrenceCopyHead.shape_ren|exact(more _ et)|exact(more _ el)|
 lift more model ArithmeticUniformStampObservers.models_ren|exact start|exact stop|exact left|exact real|].
 destruct full;cbn [attach] in client;[|exact(client J h F aX L B y a more right current)].
 refine(client _ J h F aX L B y a more right current).
 destruct prepared;intros I g target move use.
 all:let acquire:=lazymatch type of use with ArithmeticDevelopedCallerCopies.prepared _ _ _ _ _ _ _ _=>constr:(ArithmeticDevelopedCallerCopies.prepared_result)|_=>constr:(ArithmeticDevelopedCallerCopies.at_result)end in
 eapply(acquire I(rx g(rx f X))(rn g(rn f Z))(rp g(rp f P))(ren g(ren f w))(rn g(rn f Q))(rn g(rn f U))(rn g(rn f D))(rn g(rn f V))(rn g(rn f T))(rn g(rn f oh))(rn g(rn f th))(ren g(ren f s))(rn g fn)(rn g x)(rn g C)(ren g o)(rn g ux)(rn g br)target);
 [lift move granted ArithmeticDevelopedFiringDecrease.facts_ren|exact(move _ (ext _ size))|lift move base ArithmeticFusedSelectedIndexedPosition.anchor_ren|exact(move _ bc)|lift move orig ArithmeticOriginalApplicationOccurrences.origin_ren|
 lift move arg ArithmeticDevelopedFiringAfterOffsets.operand_ren|lift move pc ArithmeticDevelopedCallerFormation.result_ren|exact use].
Qed.
Definition prefix_with:=prefix_evidence false.
Lemma paired_prefix G X Z P w Q U D V T oh th p s pass m A
 (permission:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))
 (lambda:derives G(shape true(w 5)))(mp:derives G(ArithmeticUniformStampObservers.models p))(go:paired_body G X Z P w D V p s pass m A):
 ArithmeticDevelopedFiringAfterOffsets.signed_callback G X Z w p s pass m A.
Proof. exact(prefix_with false G X Z P w Q U D V T oh th p s pass m A I permission loc lambda mp go). Qed.
Theorem firing_evidence (prepared full:bool) G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (size:if full then derives G(depth w) else True)(allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (go:forall J f N F L Y B,mv G J f->bounds J(ren f p)N F L->
 derives J(pre(ren f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(ren f p)N F L Y B)->
 suffix J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 paired_choices prepared full J(rx f X)(rn f Z)(rp f P)(ren f w)(rn f D)(rn f V)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A)):derives G A.
Proof.
 pose(was:=ArithmeticDevelopedFiringOperand.at_origin G X Z P w Q U D V T oh th p q s n t l u a i j allow hit mp r op b app0 non lam).
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ hit))).
 pose(loc:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ data))).
 eapply(ArithmeticDevelopedFirstSelectedBeta.signed_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small allow hit mp r op b app0 non lam).
 intros J f N F L Y B ext fit pre0 pass tail.
 eapply(prefix_evidence prepared full J(rx f X)(rn f Z)(rp f P)(ren f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A));
 [destruct full;[exact(ext _ size)|constructor]|lift ext allow ArithmeticDevelopedFiringDecrease.facts_ren|lift ext loc ArithmeticFusedSelectedIndexedPosition.anchor_ren|lift ext was ArithmeticFusedOccurrenceCopyHead.shape_ren|
 lift ext mp ArithmeticUniformStampObservers.models_ren|exact(go J f N F L Y B ext fit pre0 pass tail)].
Qed.
Definition firing_with:=firing_evidence false.
Definition prepared_firing:=firing_evidence true true.
Theorem paired_firing G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (go:forall J f N F L Y B,mv G J f->bounds J(ren f p)N F L->
 derives J(pre(ren f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(ren f p)N F L Y B)->
 suffix J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 paired_body J(rx f X)(rn f Z)(rp f P)(ren f w)(rn f D)(rn f V)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A)):derives G A.
Proof. exact(firing_with false G X Z P w Q U D V T oh th p q s n t l u a i j A small I allow hit mp r op b app0 non lam go). Qed.
Definition classified_firing:=firing_with true.
Theorem at_firing G X Z P w Q U D V T oh th p q s n t l u a i j A (small:bounded A)
 (allow:derives G(grant X Z P w Q U D V T oh th))(hit:derives G(point X Z P w p(key n t l)i j s))
 (mp:derives G(ArithmeticUniformStampObservers.models p))(r:derives G(ArithmeticLiftedPassStorage.ready p q))(op:derives G(edge p n t l u a))(b:bounds G p n t l)
 (app0:derives G(shape false t))(non:derives G(Not(shape true t)))(lam:derives G(shape true u))
 (go:forall J f N F L Y B,mv G J f->bounds J(ren f p)N F L->
 derives J(pre(ren f p)(key(rn f(s 4))(rn f(s 8))(rn f(s 9)))(key N F L))->derives J(edge(ren f p)N F L Y B)->
 suffix J(ren f p)N F L Y B(rn f n)(rn f t)(rn f l)(rn f u)(rn f a)->
 use_body J(rx f X)(rn f Z)(rp f P)(ren f w)(rn f D)(rn f V)(ren f p)(ren f s)(fields(ren f p))N(rename_formula f A)):derives G A.
Proof.
 eapply(paired_firing G X Z P w Q U D V T oh th p q s n t l u a i j A small allow hit mp r op b app0 non lam).
 intros J f N F L Y B ext fit pre0 pass tail K g fn x C o uf ux bl br move orig selected et el pr pc bc arg I h aF aX al ar y lab more right retained.
 exact(go J f N F L Y B ext fit pre0 pass tail K g fn x C o uf ux bl br move orig selected et el pr I h aF aX al ar y lab more right).
Qed.
End ArithmeticDevelopedFiringBodyTrace.
Print Assumptions ArithmeticDevelopedFiringBodyTrace.at_firing.
Print Assumptions ArithmeticDevelopedFiringBodyTrace.paired_firing.
Print Assumptions ArithmeticDevelopedFiringBodyTrace.classified_firing.
Print Assumptions ArithmeticDevelopedFiringBodyTrace.prepared_firing.
