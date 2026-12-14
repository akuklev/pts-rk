(** The original formation row purchases a classifier history for the
    argument swept by the concrete marked beta. The two components of
    the original product are the same ones used by the purchase. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticLiftedPassProgram
 ArithmeticLiftedPassConstructors ArithmeticOccurrenceRouteAlternatives ArithmeticDevelopedSelectedContractum ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetPrefix
 ArithmeticDevelopedOffsetInduction ArithmeticDevelopedPrefixBeta ArithmeticDevelopedCallerCopies ArithmeticDevelopedCallerFormation ArithmeticSelectedStampWitness
 ArithmeticDevelopedFiringBodyTrace ArithmeticDevelopedFiringAfterOffsets ArithmeticDevelopedFiringDecrease ArithmeticDevelopedSourcePolicy ArithmeticFusedSelectedIndexedPosition
 ArithmeticTypedProductGrades ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource ArithmeticOriginalApplicationOccurrences ArithmeticOffsetSubstitutionSetup ArithmeticSourceStageSelection ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFormedBeta.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation pre:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation purchased:=ArithmeticDevelopedPrefixBeta.tracked_purchase.
Lemma run_ren q x a i F l m y ob s f:rename_formula f(run(fields q x a i)F l m y ob s)=
 run(fields(rr f q)(rn f x)(rn f a)(rn f i))(rn f F)(rn f l)(rn f m)(rn f y)(rn f ob)(rr f s).
Proof. exact(ArithmeticOccurrenceRouteAlternatives.body_ren ArithmeticDevelopedSelectedContractum.language true(fields q x a i)F l m y ob s f). Qed.
Definition accept G X (s:nat->term) x C (o:nat->term) ar m v swept target:=forall J f L H,mv G J f->
 derives J(ArithmeticDevelopedCallerFormation.data(obs(rx f X))(rn f(s 0))(rn f(s 1))(rn f x)(rn f(o 1))(rn f(o 6))(rn f(o 7))(rn f C)(rn f(o 5))L H)->
 purchased J(rn f(s 4))(rn f(s 3))(rn f(s 5))(rn f(o 1))L H(rn f ar)(rn f m)(rn f v)(rn f swept)(rn f(o 7))(rename_formula f target).
Theorem at_call G X (s:nat->term) x C o ar tag p q m v a F l y ob i t target
 (src:bounds G p(s 4)ar tag)(dst:bounds G p m v a)(route:derives G(pre p(key(s 4)ar tag)(key m v a)))
 (pt:derives G(tables q))(mt:derives G(model(q 3)(q 2)(Succ(q 3))))(real:derives G(run(fields q v a i)F l m y ob t))
 (buy:ArithmeticDevelopedCallerCopies.prepared G X s x C o ar target->derives G target)
 (go:accept G X s x C o ar m v(t 0)target):derives G target.
Proof.
 apply buy;intros J f L H move form.
 pose proof(move _ route)as path;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in path.
 pose proof(move _ pt)as pass;unfold tables in pass;rewrite ArithmeticLiftedPassProgram.model_ren in pass.
 apply(ArithmeticDevelopedPrefixBeta.tracked_beta J(rr f p)(rr f q)(rn f(s 4))(rn f(s 3))(rn f(s 5))(rn f(o 1))L H(rn f ar)(rn f tag)(rn f m)(rn f v)(rn f a)
 (rn f F)(rn f l)(rn f y)(rn f ob)(rn f i)(rr f t)(rn f(o 7))(rename_formula f target)
 (ArithmeticDevelopedPrefixBeta.lift_bounds _ _ _ _ _ _ _ move src)(ArithmeticDevelopedPrefixBeta.lift_bounds _ _ _ _ _ _ _ move dst)path pass
 ltac:(lift move mt ArithmeticCheckerFacts.model_rename)ltac:(lift move real run_ren)(go J f L H move form)).
Qed.
Local Abbreviation supply:=ArithmeticDevelopedFiringBodyTrace.prepared_purchase.
Local Abbreviation real:=ArithmeticDevelopedSelectedContractum.contractum.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation operand:=ArithmeticDevelopedFiringAfterOffsets.operand.
Definition use_contractum G X source x C o ar q m F l v a y ob i target:=forall J f t,mv G J f->
 (forall k,k<7->derives J(Le(t k)(rn f(q 0))))->
 derives J(run(fields(rr f q)(rn f v)(rn f a)(rn f i))(rn f F)(rn f l)(rn f m)(rn f y)(rn f ob)t)->
 accept J(rx f X)(rr f source)(rn f x)(rn f C)(rr f o)(rn f ar)(rn f m)(rn f v)(t 0)(rename_formula f target).
Lemma at_contractum G X s x C o ar tag p q m v a F l y ob i target
 (src:bounds G p(s 4)ar tag)(dst:bounds G p m v a)(route:derives G(pre p(key(s 4)ar tag)(key m v a)))
 (pt:derives G(tables q))(mt:derives G(model(q 3)(q 2)(Succ(q 3))))(actual:derives G(real q m F v l a y ob i))
 (buy:supply G X s x C o ar)(go:use_contractum G X s x C o ar q m F l v a y ob i target):derives G target.
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticDevelopedSelectedContractum.language G true(fields q v a i)F l m y ob);[exact actual|].
 intros J f t move fit op;pose proof(move _ route)as path;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in path.
 pose proof(move _ pt)as pass;unfold tables in pass;rewrite ArithmeticLiftedPassProgram.model_ren in pass.
 exact(at_call J(rx f X)(rr f s)(rn f x)(rn f C)(rr f o)(rn f ar)(rn f tag)(rr f p)(rr f q)(rn f m)(rn f v)(rn f a)(rn f F)(rn f l)(rn f y)(rn f ob)(rn f i)t _
 (ArithmeticDevelopedPrefixBeta.lift_bounds _ _ _ _ _ _ _ move src)(ArithmeticDevelopedPrefixBeta.lift_bounds _ _ _ _ _ _ _ move dst)path pass
 ltac:(lift move mt ArithmeticCheckerFacts.model_rename)op (buy J f _ move)(go J f t move fit op)).
Qed.
Definition from_original G X Z P w Q U D V T oh th s fn x C o ar br
 (allow:derives G(grant X Z P w Q U D V T oh th))(depth:derives G(ArithmeticDevelopedSourcePolicy.depth w))
 (loc:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(cut:derives G(Le(Succ(s 3))(s 0)))
 (orig:derives G(original X(s 0)(s 1)fn x C o))(arg:derives G(operand X Z w s x(o 0)(o 12)ar br))
 (formed:derives G(ArithmeticDevelopedCallerFormation.result(obs X)(s 0)(s 1)x(o 1)(o 6)(o 7)C(o 5))):
 supply G X s x C o ar.
Proof.
 intros J f target move use.
 eapply(ArithmeticDevelopedCallerCopies.prepared_result J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)
 (rr f s)(rn f fn)(rn f x)(rn f C)(rr f o)(rn f ar)(rn f br)target);
 [lift move allow ArithmeticDevelopedFiringDecrease.facts_ren|exact(move _ depth)|lift move loc ArithmeticFusedSelectedIndexedPosition.anchor_ren|
 exact(move _ cut)|lift move orig ArithmeticOriginalApplicationOccurrences.origin_ren|lift move arg ArithmeticDevelopedFiringAfterOffsets.operand_ren|
 lift move formed ArithmeticDevelopedCallerFormation.result_ren|exact use].
Qed.
Definition selected G X Z w p (s pass:nat->term)m target:=forall K f fn x C o uf ux bl br,mv G K f->
 derives K(original(rx f X)(rn f(s 0))(rn f(s 1))fn x C o)->
 derives K(ArithmeticFusedOccurrenceCopyChoice.picked(ArithmeticFusedSelectedQuerySource.box(rr f w))(rn f(s 3))fn)->
 derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->derives K(ArithmeticTypedProductGrades.bounds(o 3)(o 5)(rn f(w 7)))->
 derives K(operand(rx f X)(rn f Z)(rr f w)(rr f s)x(o 0)(o 12)ux br)->
 forall J h F v L b y a,mv K J h->
 derives J(pre(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h uf)(rn h bl))(key(rn h(rn f m))F L))->
 derives J(pre(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h ux)(rn h br))(key(rn h(rn f m))v b))->
 use_contractum J(rx h(rx f X))(rr h(rr f s))(rn h x)(rn h C)(rr h o)(rn h ux)(rr h(rr f pass))(rn h(rn f m))F L v b y a(rn h(o 3))(rename_formula h(rename_formula f target)).
Theorem at_prefix G X Z P w Q U D V T oh th p s pass m target
 (allow:derives G(grant X Z P w Q U D V T oh th))(depth:derives G(ArithmeticDevelopedSourcePolicy.depth w))
 (loc:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(pt:derives G(tables pass))(mt:derives G(model(pass 3)(pass 2)(Succ(pass 3))))
 (go:selected G X Z w p s pass m target):
 ArithmeticDevelopedFiringAfterOffsets.signed_callback G X Z w p s pass m target.
Proof.
 intros K f fn x C o uf ux bl br move orig pick et el prices formed cut arg J h F v L b y a more ls ld rs rd left right real0.
 pose proof(move _ allow)as grant0;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in grant0.
 pose proof(move _ loc)as loc0;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in loc0.
 pose proof(move _ pt)as p0;unfold tables in p0;rewrite ArithmeticLiftedPassProgram.model_ren in p0.
 pose proof(move _ mt)as m0;rewrite ArithmeticCheckerFacts.model_rename in m0.
 eapply(at_contractum J(rx h(rx f X))(rr h(rr f s))(rn h x)(rn h C)(rr h o)(rn h ux)(rn h br)(rr h(rr f p))(rr h(rr f pass))
 (rn h(rn f m))v b F L y a(rn h(o 3))_ rs rd right ltac:(lift more p0 ArithmeticLiftedPassProgram.model_ren)ltac:(lift more m0 ArithmeticCheckerFacts.model_rename)real0).
 - eapply(from_original J(rx h(rx f X))(rn h(rn f Z))(rp h(rp f P))(rr h(rr f w))(rn h(rn f Q))(rn h(rn f U))(rn h(rn f D))(rn h(rn f V))(rn h(rn f T))(rn h(rn f oh))(rn h(rn f th))
 (rr h(rr f s))(rn h fn)(rn h x)(rn h C)(rr h o)(rn h ux)(rn h br));
 [lift more grant0 ArithmeticDevelopedFiringDecrease.facts_ren|exact(more _ (move _ depth))|lift more loc0 ArithmeticFusedSelectedIndexedPosition.anchor_ren|
 exact(more _ cut)|lift more orig ArithmeticOriginalApplicationOccurrences.origin_ren|lift more arg ArithmeticDevelopedFiringAfterOffsets.operand_ren|
 lift more formed ArithmeticDevelopedCallerFormation.result_ren].
 - exact(go K f fn x C o uf ux bl br move orig pick et el prices arg J h F v L b y a more left right).
Qed.
End ArithmeticDevelopedFormedBeta.
Print Assumptions ArithmeticDevelopedFormedBeta.at_call.
Print Assumptions ArithmeticDevelopedFormedBeta.at_contractum.
Print Assumptions ArithmeticDevelopedFormedBeta.at_prefix.
