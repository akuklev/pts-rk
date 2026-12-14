(** Starting from the original copied application, construct a classifier
    packet at the actual final argument of any registered offset prefix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticStandardProgram ArithmeticStandardChainSyntax
 ArithmeticModelCarrier ArithmeticSelectedStampPrefixSupply ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedZeroSelection
 ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction
 ArithmeticDevelopedPrefixInitial ArithmeticDevelopedPrefixTravel ArithmeticDevelopedPrefixState ArithmeticDevelopedPrefixWitness ArithmeticDevelopedPrefixAdvance
 ArithmeticDevelopedClassifierHistory ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedClassifierTravel ArithmeticTypingOffsetOperations ArithmeticOffsetSubstitutionSetup
 ArithmeticDevelopedPrefixBudget ArithmeticDevelopedInsertionModels ArithmeticFusedIndexedProductStart ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticProjectedRawInput.
Module ArithmeticDevelopedCallerPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation pi:=(binary TPi). Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation width:=ArithmeticFusedOccurrenceCopyOffsetEdge.size. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation packet:=ArithmeticDevelopedInsertionModels.packet. Local Abbreviation reserve:=ArithmeticDevelopedPrefixBudget.reserve.
Local Abbreviation avail:=ArithmeticDevelopedPrefixTravel.available. Local Abbreviation tab:=ArithmeticDevelopedPrefixWitness.tables.
Local Abbreviation node:=ArithmeticFusedIndexedProductStart.node_size. Local Abbreviation sorts:=ArithmeticFusedIndexedProductStart.sort_size.
Definition output G m v j target:=forall K g c s l b,mv G K g->packet K(rn g m)(rn g v)c s l b(rn g j)->derives K(rename_formula g target).
Local Abbreviation vertex:=ArithmeticDevelopedClassifierOffsets.vertex.
Definition traced G m v j root target:=forall K g c s l b,mv G K g->packet K(rn g m)(rn g v)c s l b(rn g j)->
 ArithmeticDevelopedClassifierTravel.certificate K(rn g root)(vertex(rn g m)(rn g v)c s l b)->derives K(rename_formula g target).
Definition located_history G p q w n arg tag m v a cod s l b j target
 (raw:derives G(cfg q))(money:derives G(Le(reserve w j)(low q)))(wide:derives G(Le w(low q)))(budget:derives G(avail p q w))
 (initial:derives G(ArithmeticDevelopedPrefixInitial.start q w n arg cod s l b j))
 (start:bounds G p n arg tag)(stop:bounds G p m v a)(history:derives G(path p(key n arg tag)(key m v a)))
 (go:traced G m v j(vertex n arg cod s l b)target):derives G target.
Proof.
 eapply(ArithmeticDevelopedPrefixBudget.acquire G q w j target raw money);intros J f H T X D K ext bank.
 pose(Q:=qr f q);pose(P:=ren f p);pose(root:=vertex(rn f n)(rn f arg)(rn f cod)(rn f s)(rn f l)(rn f b));pose(z:=ArithmeticDevelopedClassifierHistory.tables Q(rn f w)(node Q(rn f w))H(sorts Q(rn f w))T(rn f j)root).
 pose(seed:=ArithmeticDevelopedClassifierTravel.initial J Q(rn f w)(rn f j)H T X D K(rn f n)(rn f arg)(rn f cod)(rn f s)(rn f l)(rn f b)
 bank(ext _ wide)ltac:(lift ext initial ArithmeticDevelopedPrefixInitial.start_ren)).
 assert(bs:bounds J P(rn f n)(rn f arg)(rn f tag)).
 { destruct start as [[nn tt] ll];unfold P;split;[split|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(ext _ nn)|exact(ext _ tt)|exact(ext _ ll)]. }
 assert(bd:bounds J P(rn f m)(rn f v)(rn f a)).
 { destruct stop as [[nn tt] ll];unfold P;split;[split|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(ext _ nn)|exact(ext _ tt)|exact(ext _ ll)]. }
 pose proof(ext _ history)as route;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in route.
 pose(result:=ArithmeticDevelopedClassifierTravel.along J P Q(rn f w)(rn f j)(node Q(rn f w))H(sorts Q(rn f w))T X D K root
 (rn f n)(rn f arg)(rn f tag)(rn f m)(rn f v)(rn f a)ltac:(lift ext budget ArithmeticDevelopedPrefixTravel.available_ren)bank bs bd route seed).
 eapply(ArithmeticDevelopedClassifierHistory.open_witness J z(rn f m)(rn f v)_ result);intros L g slot more state0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ ext more);pose(qq:=qr g Q).
 assert(ze:forall i,i<13->ren g z i=ArithmeticDevelopedClassifierHistory.tables qq(rn g(rn f w))(rn g(node Q(rn f w)))(rn g H)(rn g(sorts Q(rn f w)))(rn g T)(rn g(rn f j))(rn g root)i)
 by(intros;apply ArithmeticDevelopedClassifierHistory.tables_ren).
 rewrite(ArithmeticDevelopedClassifierHistory.point_ext _ _ _ _ slot slot ze (fun _ _=>eq_refl)),ArithmeticDevelopedClassifierHistory.as_state in state0.
 pose(cfg0:=and_left _ _ _ bank);pose proof(more _ cfg0)as cfg1;rewrite ArithmeticTypingOffsetSetup.conditions_rename in cfg1.
 pose(next:=ArithmeticDevelopedPrefixInitial.leave L qq _ _ _ _ _ _ _ _ _ _ _ _ cfg1(and_left _ _ _ state0)).
 clearbody next;repeat rewrite rename_term_comp in next;eapply(go L _ _ _ _ _ both next).
 refine(ArithmeticDevelopedClassifierTravel.Certificate L _ _ _ _ _ (ArithmeticTypingOffsetOperations.offset_original _ qq cfg1)(ArithmeticTypingOffsetOperations.offset_model _ qq cfg1)_).
 pose proof(and_right _ _ _ state0)as path0;unfold root in path0;rewrite ArithmeticDevelopedClassifierOffsets.vertex_ren in path0;
 repeat rewrite rename_term_comp in path0;rewrite ArithmeticDevelopedClassifierOffsets.vertex_ren;exact path0.
Qed.
Definition located G p q w n arg tag m v a cod s l b j target
 (raw:derives G(cfg q))(money:derives G(Le(reserve w j)(low q)))(wide:derives G(Le w(low q)))(budget:derives G(avail p q w))
 (initial:derives G(ArithmeticDevelopedPrefixInitial.start q w n arg cod s l b j))
 (start:bounds G p n arg tag)(stop:bounds G p m v a)(history:derives G(path p(key n arg tag)(key m v a)))
 (go:output G m v j target):derives G target.
Proof.
 eapply(located_history G p q w n arg tag m v a cod s l b j target raw money wide budget initial start stop history).
 intros K g c r d e move packet0 _;exact(go K g c r d e move packet0).
Qed.
Theorem tracked G p n arg tag m v a cod s l b j target
 (old:packet G n arg cod s l b j)(start:bounds G p n arg tag)(stop:bounds G p m v a)
 (history:derives G(path p(key n arg tag)(key m v a)))(go:traced G m v j(vertex n arg cod s l b)target):derives G target.
Proof.
 destruct old as [[U [UR [um us]]] [V [VR [vm vs]]] [Y [YR [ym ys]]] [Z [ZR [zm zs]]] [F [FR [fm fs]]] A B C D R N H T chain0 run].
 pose(w:=ArithmeticFusedZeroSelection.sum[Succ(rank p);width p;Succ n;arg;cod;s;l;b;pi l b;U;V;Y;Z;F;A;B;C;D]).
 eapply(ArithmeticSelectedStampPrefixSupply.offset G(reserve w j)(rank p)target);intros J f q ext size amount raw.
 assert(money:derives J(Le(reserve(rn f w)(rn f j))(low q)))by(rewrite size,ArithmeticDevelopedPrefixBudget.reserve_ren;apply reflexive).
 assert(wide:derives J(Le(rn f w)(low q))).
 { rewrite size;apply(ext(Le w(reserve w j)));unfold reserve;apply ArithmeticFusedZeroSelection.component,ArithmeticFusedZeroSelection.first. }
 assert(paid:forall t,ArithmeticFusedZeroSelection.position t [Succ(rank p);width p;Succ n;arg;cod;s;l;b;pi l b;U;V;Y;Z;F;A;B;C;D]->derives J(Le(rn f t)(rn f w))).
 { intros t pos;exact(ext _ (ArithmeticFusedZeroSelection.component _ _ _ pos)). }
 pose(P:=ren f p).
 assert(space:derives J(avail P q(rn f w))).
 { unfold avail,P;rewrite <-ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren,<-ArithmeticUniformStampObservers.rank_ren,amount.
   apply and_intro;[eapply transitive;[apply(paid (width p));apply ArithmeticFusedZeroSelection.further,ArithmeticFusedZeroSelection.first|exact wide]|apply and_intro;[apply reflexive|apply(paid(Succ(rank p)));apply ArithmeticFusedZeroSelection.first]]. }
 assert(initial:derives J(ArithmeticDevelopedPrefixInitial.start q(rn f w)(rn f n)(rn f arg)(rn f cod)(rn f s)(rn f l)(rn f b)(rn f j))).
 { let fit t:=eapply transitive;[apply(paid t);repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]|exact wide] in
   let row w0 r0 m0 f0:=eapply(ArithmeticModelCarrier.original_fact J(rn f w0)_(rn f r0)_);
    [fit w0|lift ext m0 model_rename|exact(ArithmeticTypingOffsetSetup.source_original _ _ raw)|
    let a:=fresh in pose proof(ext _ f0)as a;rewrite fact_rename in a;cbn[map]in a;try rewrite ArithmeticBinaryConstructors.binary_rename in a;exact a] in
   apply and_intro;[row U UR um us|apply and_intro;[row V VR vm vs|apply and_intro;[row Y YR ym ys|apply and_intro;[row Z ZR zm zs|apply and_intro;[row F FR fm fs|apply and_intro;[|]]]]]];
   [eapply(ArithmeticDevelopedInsertionModels.include_path J q(rn f A)(rn f B)(rn f C)(rn f D)(rn f R)(rn f N)(rn f H)(rn f T));
    [exact raw|lift ext chain0 ArithmeticStandardChainSyntax.chain_rename|fit A|fit B|fit C|fit D|pose proof(ext _ run)as a0;rewrite ArithmeticStandardProgram.fact_rename,ArithmeticBinaryConstructors.binary_rename in a0;exact a0]|].
   repeat apply and_intro;first[apply(paid(Succ n))|apply(paid arg)|apply(paid cod)|apply(paid s)|apply(paid l)|apply(paid b)|rewrite <-ArithmeticBinaryConstructors.binary_rename;apply(paid(pi l b))];
   repeat first[apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further]. }
 eapply(located_history J P q(rn f w)(rn f n)(rn f arg)(rn f tag)(rn f m)(rn f v)(rn f a)(rn f cod)(rn f s)(rn f l)(rn f b)(rn f j)_ raw money wide space initial).
 - destruct start as [[nn tt] ll];unfold P;split;[split|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(ext _ nn)|exact(ext _ tt)|exact(ext _ ll)].
 - destruct stop as [[nn tt] ll];unfold P;split;[split|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(ext _ nn)|exact(ext _ tt)|exact(ext _ ll)].
 - pose proof(ext _ history)as r0;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in r0;exact r0.
 - intros K g c x y z more result hist;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in result.
   rewrite ArithmeticDevelopedClassifierOffsets.vertex_ren in hist;repeat rewrite rename_term_comp in hist.
   eapply(go K _ c x y z(ArithmeticSourceStageSelection.compose _ _ _ _ _ ext more)result);rewrite ArithmeticDevelopedClassifierOffsets.vertex_ren;exact hist.
Qed.
Theorem along G p n arg tag m v a cod s l b j target
 (old:packet G n arg cod s l b j)(start:bounds G p n arg tag)(stop:bounds G p m v a)
 (history:derives G(path p(key n arg tag)(key m v a)))(go:output G m v j target):derives G target.
Proof.
 eapply(tracked G p n arg tag m v a cod s l b j target old start stop history).
 intros K g c x y z more packet0 _;exact(go K g c x y z more packet0).
Qed.
End ArithmeticDevelopedCallerPrefix.
Print Assumptions ArithmeticDevelopedCallerPrefix.along.
Print Assumptions ArithmeticDevelopedCallerPrefix.tracked.
