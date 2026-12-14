(** At the registered first firing, retain the original application and
    the concrete substitution row together with its typed lambda body. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ArithmeticFusedSelectedTypedMark StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticDomainSyntax ArithmeticInductionSyntax
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyTree ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedQuerySource ArithmeticTypedProductGrades ArithmeticFusedOccurrenceCopyRequests
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedFiringDecrease ArithmeticDevelopedFiringAfterOffsets ArithmeticDevelopedSelectedContractum
 ArithmeticDevelopedRootCallee ArithmeticDevelopedRootOperand ArithmeticDevelopedCallerFormation ArithmeticFusedSelectedPathStart ArithmeticDevelopedOffsetContractum ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix
 ArithmeticOccurrenceRouteAlternatives ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRootFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.anchor.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key. Local Abbreviation hist:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation pi:=(binary TPi).
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.run. Local Abbreviation fields:=ArithmeticDevelopedSelectedContractum.fields.
Local Abbreviation contract:=ArithmeticDevelopedSelectedContractum.contractum. Local Abbreviation formed:=ArithmeticDevelopedRootCallee.declaration.
Definition same_operand G X P w N E k c n ua uf(e:derives G(Eq uf ua))(old:derives G(pos X P w N E k c n ua)):
 derives G(pos X P w N E k c n uf).
Proof.
 pose(state:=and_right _ _ _ old);apply and_intro;[exact(and_left _ _ _ old)|apply and_intro;[exact(and_left _ _ _ state)|]].
 pose(tail0:=and_right _ _ _ state);apply and_intro;[exact(and_left _ _ _ tail0)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ tail0))|]].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ tail0))];repeat first[split|apply eq_reflexivity|apply symmetry;exact e|exact tt].
Qed.
Definition observed_with (extra:list formula->(nat->nat)->(nat->nat)->(nat->term)->term->Type->Type)(body:parameters->term->term->term->term->term->term->term->term->term->formula) G M q n D V F L arg b y a i j target:=forall J f s,mv G J f->
 (forall k,k<7->derives J(Le(s k)(rn f(q 0))))->
 derives J(run(fields(rr f q)(rn f arg)(rn f b)(rn f i))(rn f F)(rn f L)(rn f n)(rn f y)(rn f a)s)->
 forall K g B ca cb,mv J K g->derives K(Eq(rn g(rn f V))(pi(rn g(s 2))B))->
 derives K(body(rename_parameters g(rename_parameters f M))(rn g(rn f n))(rn g(rn f D))(rn g(s 2))(rn g(s 3))B ca(rn g(rn f i))cb(rn g(rn f j)))->
 extra K f g s B(derives K(rename_formula g(rename_formula f target))).
Definition observed_for:=observed_with(fun _ _ _ _ _ A=>A).
Definition original_child X Z n D f g (s:nat->term) B:=ArithmeticFusedSelectedTypedMark.row(rx g(rx f X))(rn g(rn f Z))(Succ(rn g(rn f n)))
 (binary GExtend(rn g(rn f D))(rn g(s 2)))(rn g(s 3))B(rn g(s 6)).
Definition stamped X Z n D:=observed_with(fun K f g s B A=>derives K(original_child X Z n D f g s B)->A).
Definition marked X Z n D l init:=observed_with(fun K f g s B A=>derives K(Imp(Eq(rn g(rn f l))(rn g(rn f init)))(original_child X Z n D f g s B))->A).
Definition observed:=observed_for formed.
Theorem at_marked_contractum G X Z P w Q U D V T oh th p N E k c n uf l m F L fn x C o q arg b y a M target
 (gr:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(pos X P w N E k c n uf))
 (or0:derives G(orig X N E fn x C o))(selected:derives G(pick(box w)c fn))
 (src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(hist p(key n uf l)(key m F L)))
 (real:derives G(contract q m F arg L b y a(o 3)))(at0:derives G(Eq m(w 3)))(inside:derives G(inc(obs X)M))
 (go:marked X Z m D l(w 6) formed G M q m D V F L arg b y a(o 3)(o 5)target):derives G target.
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticDevelopedSelectedContractum.language G true(fields q arg b(o 3))F L m y a);[exact real|].
 intros J f s ext fit row;pose proof(ext _ route)as history;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in history.
 eapply(ArithmeticDevelopedRootCallee.at_beta_entry J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f Q)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f p)(rr f q)
 (rn f N)(rn f E)(rn f k)(rn f c)(rn f n)(rn f uf)(rn f l)(rn f m)(rn f F)(rn f L)(rn f fn)(rn f x)(rn f C)(rr f o)(rn f arg)(rn f b)(rn f y)(rn f a)s(rename_parameters f M)_);
 [lift ext gr ArithmeticDevelopedFiringDecrease.facts_ren|lift ext loc ArithmeticFusedSelectedIndexedPosition.anchor_ren|lift ext or0 ArithmeticOriginalApplicationOccurrences.origin_ren|
 lift ext selected ArithmeticFusedOccurrenceCopyChoice.picked_ren|exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext src)|
 exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext dst)|exact history|exact row|exact(ext _ at0)|lift ext inside ArithmeticTypedSourceTransfer.includes_rename|exact(go J f s ext fit row)].
Qed.
Theorem at_contractum G X Z P w Q U D V T oh th p N E k c n uf l m F L fn x C o q arg b y a M target
 (gr:derives G(grant X Z P w Q U D V T oh th))(loc:derives G(pos X P w N E k c n uf))
 (or0:derives G(orig X N E fn x C o))(selected:derives G(pick(box w)c fn))
 (src:bounds G p n uf l)(dst:bounds G p m F L)(route:derives G(hist p(key n uf l)(key m F L)))
 (real:derives G(contract q m F arg L b y a(o 3)))(at0:derives G(Eq m(w 3)))(inside:derives G(inc(obs X)M))
 (go:observed G M q m D V F L arg b y a(o 3)(o 5)target):derives G target.
Proof.
 eapply(at_marked_contractum G X Z P w Q U D V T oh th p N E k c n uf l m F L fn x C o q arg b y a M target gr loc or0 selected src dst route real at0 inside).
 intros J f s more fit fired K g B ca cb step prod body mark0;exact(go J f s more fit fired K g B ca cb step prod body).
Qed.
Definition selected_using (extra:list formula->term->term->term->term->term->term->Type->Type) (observe:list formula->ArithmeticSelectedStampWitness.settings->term->term->term->parameters->(nat->term)->term->term->term->term->term->term->term->term->term->term->term->formula->Type) G X Z w p (s pass:nat->term) m D V M target:=forall K f fn x C o uf ux bl br,mv G K f->
 derives K(orig(rx f X)(rn f(s 0))(rn f(s 1))fn x C o)->derives K(pick(box(rr f w))(rn f(s 3))fn)->
 extra K(rn f(w 3))(rn f(w 5))(rn f(w 4))(rn f V)(o 0)(o 1)(derives K(Eq uf(rn f(s 5)))->derives K(Eq bl(rn f(w 6)))->derives K(ArithmeticTypedProductGrades.bounds(o 3)(o 5)(rn f(w 7)))->
 derives K(ArithmeticDevelopedCallerFormation.result(obs(rx f X))(rn f(s 0))(rn f(s 1))x(o 1)(o 6)(o 7)C(o 5))->derives K(Le(Succ(rn f(s 3)))(rn f(s 0)))->
 forall J h F arg L b y a,mv K J h->
 derives J(hist(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h uf)(rn h bl))(key(rn h(rn f m))F L))->
 derives J(hist(rr h(rr f p))(key(rn h(rn f(s 4)))(rn h ux)(rn h br))(key(rn h(rn f m))arg b))->
 bounds J(rr h(rr f p))(rn h(rn f m))F L->
 derives J(ArithmeticDevelopedRootOperand.input(rx h(rx f X))(rr h(rr f w))(rn h(rn f(s 1)))(rn h x)(rn h(o 0))(rn h(o 12))arg b)->
 observe J(rx h(rx f X))(rn h(rn f Z))(rn h(rn f m))(rn h(rn f D))(rename_parameters h(rename_parameters f M))(rr h(rr f pass))(rn h(rn f m))(rn h(rn f D))(rn h(rn f V))F L arg b y a(rn h(o 3))(rn h(o 5))(rename_formula h(rename_formula f target))).
Definition selected_in extra body G X:=selected_using extra(fun J _ _ _ _=>observed_for body J)G X Zero.
Definition selected_at (extra:list formula->term->term->term->term->Type->Type):=selected_in(fun G _ _=>extra G).
Definition plain (_:list formula)(_:term)(_:term)(_:term)(_:term)(tail:Type):=tail.
Definition selected_for:=selected_at plain.
Definition selected:=selected_for formed.
Theorem at_signed_prefix G X Z P w Q U D V T oh th p s pass m M target(gr:derives G(grant X Z P w Q U D V T oh th))
 (loc:derives G(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(at0:derives G(Eq m(w 3)))(inside:derives G(inc(obs X)M))
 (go:selected_using (fun _ _ _ _ _ _ _ A=>A)(fun J Y Z1 n D=>stamped Y Z1 n D formed J) G X Z w p s pass m D V M target):ArithmeticDevelopedFiringAfterOffsets.signed_callback G X Z w p s pass m target.
Proof.
 intros K f fn x C o uf ux bl br ext orig0 picked et el grades form cut operand J h F arg L b y a more src dst asrc adst left right real.
 pose proof(ext _ loc)as l0;rewrite ArithmeticFusedSelectedIndexedPosition.anchor_ren in l0.
 pose(ln:=same_operand K(rx f X)(rp f P)(rr f w)(rn f(s 0))(rn f(s 1))(rn f(s 2))(rn f(s 3))(rn f(s 4))(rn f(s 5))uf et l0).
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
 eapply(at_marked_contractum J(rx h(rx f X))(rn h(rn f Z))(rp h(rp f P))(rr h(rr f w))(rn h(rn f Q))(rn h(rn f U))(rn h(rn f D))(rn h(rn f V))(rn h(rn f T))
 (rn h(rn f oh))(rn h(rn f th))(rr h(rr f p))(rn h(rn f(s 0)))(rn h(rn f(s 1)))(rn h(rn f(s 2)))(rn h(rn f(s 3)))(rn h(rn f(s 4)))
 (rn h uf)(rn h bl)(rn h(rn f m))F L(rn h fn)(rn h x)(rn h C)(rr h o)(rr h(rr f pass))arg b y a(rename_parameters h(rename_parameters f M))_);
 [lift more g0 ArithmeticDevelopedFiringDecrease.facts_ren|lift more ln ArithmeticFusedSelectedIndexedPosition.anchor_ren|
 lift more orig0 ArithmeticOriginalApplicationOccurrences.origin_ren|lift more picked ArithmeticFusedOccurrenceCopyChoice.picked_ren|exact src|exact dst|exact left|exact real|
 exact(more _ (ext _ at0))|lift more in0 ArithmeticTypedSourceTransfer.includes_rename| ].
 intros W z fields0 next fit run0 V1 g B ca cb step prod body entry.
 eapply(go K f fn x C o uf ux bl br ext orig0 picked et el grades form cut J h F arg L b y a more left right dst input W z fields0 next fit run0 V1 g B ca cb step prod body).
 eapply imp_elim;[exact entry|exact(step _ (next _ (more _ el)))].
Qed.
Theorem at_prefix G X Z P w Q U D V T oh th p s pass m M target(gr:derives G(grant X Z P w Q U D V T oh th))
 (loc:derives G(pos X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(at0:derives G(Eq m(w 3)))(inside:derives G(inc(obs X)M))
 (go:selected G X w p s pass m D V M target):ArithmeticDevelopedFiringAfterOffsets.signed_callback G X Z w p s pass m target.
Proof.
 eapply(at_signed_prefix G X Z P w Q U D V T oh th p s pass m M target gr loc at0 inside).
 intros K f fn x C o uf ux bl br ext orig0 picked et el grades form cut J h F arg L b y a more left right dst input W z fields0 next fit run0 V1 g B ca cb step prod body child.
 exact(go K f fn x C o uf ux bl br ext orig0 picked et el grades form cut J h F arg L b y a more left right dst input W z fields0 next fit run0 V1 g B ca cb step prod body).
Qed.
End ArithmeticDevelopedRootFiring.
Print Assumptions ArithmeticDevelopedRootFiring.at_prefix.
Print Assumptions ArithmeticDevelopedRootFiring.at_signed_prefix.
