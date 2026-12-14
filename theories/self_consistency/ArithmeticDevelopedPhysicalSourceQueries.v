(** Grade queries carried by the result of an actual ranked sweep. Each
    registered source at the same physical input can request its own pair
    of grades, including after substitution of its classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRankStampWitness ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition
 ArithmeticFusedSelectedContext ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRegisteredSubject
 ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticFusedOccurrenceCopyTree ArithmeticSelectedStampWitness
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticHereditaryNormalSetup ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedSelectedBetaQueries ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticTreeCodes ArithmeticCallSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedPhysicalSourceQueries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry. Local Abbreviation both:=ArithmeticDevelopedSelectedBetaQueries.both.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation size:=ArithmeticFusedSelectedTypedMark.size.
Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition room X p:=Add(size X)(Add(carrier(obs X))(rank p)).
Definition limits p n t l:=And(Le n(rank p))(And(Le t(rank p))(Le l(rank p))).
Definition point X Z P w K Y (addr:fs) D p n k arg t l y b (s:fs):=
 Imp(And(reg X Z P w addr(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6))
  (And(limits p(addr 4)(s 2)(s 3))(And(limits p n t l)(path p(key(addr 4)(s 2)(s 3))(key n t l)))))
 (both(obs X)K Y(addr 0)(addr 1)D p n k arg(s 4)t l y b).
Definition response X Z P w K Y addr D p n k arg t l y b:=ArithmeticBoundedQuantifierBlocks.alls 7(room X p)
 (point(ArithmeticSelectedStampWitness.lift 7 X)(up 7 Z)(ArithmeticOffsetSubstitutionSetup.up_parameters 7 P)(ren(fun i=>7+i)w)
 (up_parameters 7 K)(up_parameters 7 Y)(ren(fun i=>7+i)addr)(up 7 D)(ren(fun i=>7+i)p)(up 7 n)(up 7 k)(up 7 arg)(up 7 t)(up 7 l)(up 7 y)(up 7 b)Var).
Definition reg_ext := ArithmeticDevelopedRegisteredSubject.reg_ext.
Lemma point_ext X Z P w v K Y addr a D p q n k arg t l y b s z
 (wv:forall i,w i=v i)(ad:forall i,addr i=a i)(pq:forall i,p i=q i)(sz:forall i,i<7->s i=z i):
 point X Z P w K Y addr D p n k arg t l y b s=point X Z P v K Y a D q n k arg t l y b z.
Proof.
 assert(rk:rank p=rank q)by(unfold rank;repeat rewrite pq;reflexivity).
 unfold point,limits,both;rewrite(reg_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ wv ad),rk,(ArithmeticDevelopedOffsetPrefix.path_ext p q _ _ pq).
 repeat rewrite sz by lia;repeat rewrite ad.
 rewrite(ArithmeticDevelopedSweepPriceQuery.query_ext _ _ _ p q _ _ _ _ _ pq),
 (ArithmeticDevelopedEndpointPriceQuery.query_ext _ _ _ _ _ p q _ _ _ _ _ _ _ pq);reflexivity.
Qed.
Lemma point_ren X Z P w K Y addr D p n k arg t l y b s f:
 rename_formula f(point X Z P w K Y addr D p n k arg t l y b s)=
 point(rx f X)(rn f Z)(rp f P)(ren f w)(rename_parameters f K)(rename_parameters f Y)(ren f addr)(rn f D)(ren f p)
 (rn f n)(rn f k)(rn f arg)(rn f t)(rn f l)(rn f y)(rn f b)(ren f s).
Proof. unfold point,reg,limits,both;cbn[rename_formula];rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren,ArithmeticUniformStampObservers.rank_ren,
 ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticDevelopedEndpointPriceQuery.query_ren,
 ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma point_sub X Z P w K Y addr D p n k arg t l y b s f:
 subst_formula f(point X Z P w K Y addr D p n k arg t l y b s)=
 point(sx f X)(st f Z)(sp f P)(sub f w)(subst_parameters f K)(subst_parameters f Y)(sub f addr)(st f D)(sub f p)
 (st f n)(st f k)(st f arg)(st f t)(st f l)(st f y)(st f b)(sub f s).
Proof. unfold point,reg,limits,both;cbn[subst_formula];rewrite ArithmeticFusedSelectedIndexedQuery.contents_sub,ArithmeticUniformSweepActions.rank_sub,
 ArithmeticDevelopedOffsetPrefix.path_sub,!ArithmeticFusedOccurrenceCopyTree.key_sub,ArithmeticDevelopedSweepPriceQuery.query_sub,ArithmeticDevelopedEndpointPriceQuery.query_sub,
 ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma response_bounded X Z P w K Y addr D p n k arg t l y b:bounded(response X Z P w K Y addr D p n k arg t l y b).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,limits,reg,ArithmeticFusedSelectedIndexedQuery.contents,ArithmeticFusedSelectedIndexedQuery.occurrence,both;
 repeat first[apply ArithmeticFusedSelectedIndexedPosition.position_bounded|apply ArithmeticDevelopedOffsetPrefix.path_bounded|
 apply ArithmeticDevelopedSweepPriceQuery.bounded_query|apply ArithmeticDevelopedEndpointPriceQuery.bounded_query|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Lemma room_ren X p f:rn f(room X p)=room(rx f X)(ren f p).
Proof. unfold room;cbn[rename_term];rewrite ArithmeticFusedSelectedTypedMark.size_ren,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
Lemma room_sub X p f:st f(room X p)=room(sx f X)(sub f p).
Proof. unfold room;cbn[subst_term];rewrite ArithmeticUniformSweepActions.rank_sub;unfold size,ArithmeticFusedSelectedTypedMark.key;rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma response_ren X Z P w K Y addr D p n k arg t l y b f:
 rename_formula f(response X Z P w K Y addr D p n k arg t l y b)=
 response(rx f X)(rn f Z)(rp f P)(ren f w)(rename_parameters f K)(rename_parameters f Y)(ren f addr)(rn f D)(ren f p)
 (rn f n)(rn f k)(rn f arg)(rn f t)(rn f l)(rn f y)(rn f b).
Proof. unfold response;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,room_ren,
 ArithmeticSelectedStampWitness.ren_lift,ArithmeticOffsetSubstitutionSetup.up_parameters_rename,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename.
 f_equal;apply point_ext;try (intro i;apply ArithmeticBoundedClauseSyntax.up_rename).
 intros i h;unfold ren;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h.
Qed.
Lemma response_sub X Z P w K Y addr D p n k arg t l y b f:
 subst_formula f(response X Z P w K Y addr D p n k arg t l y b)=
 response(sx f X)(st f Z)(sp f P)(sub f w)(subst_parameters f K)(subst_parameters f Y)(sub f addr)(st f D)(sub f p)
 (st f n)(st f k)(st f arg)(st f t)(st f l)(st f y)(st f b).
Proof. unfold response;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,room_sub,ArithmeticSelectedStampWitness.sub_lift,
 ArithmeticOffsetSubstitutionSetup.up_parameters_subst,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up.
 f_equal;apply point_ext;try (intro i;apply ArithmeticGroundHornSyntax.lifted_up).
 intros i h;apply ArithmeticGroundHornSyntax.lifts_before;exact h.
Qed.
Lemma response_ext X Z P w v K Y addr a D p q n k arg t l y b
 (wv:forall i,w i=v i)(ad:forall i,addr i=a i)(pq:forall i,p i=q i):
 response X Z P w K Y addr D p n k arg t l y b=response X Z P v K Y a D q n k arg t l y b.
Proof.
 unfold response,room;assert(rk:rank p=rank q)by(unfold rank;repeat rewrite pq;reflexivity).
 rewrite rk;f_equal;apply point_ext;intros i;unfold ren;first[rewrite wv;reflexivity|rewrite ad;reflexivity|rewrite pq;reflexivity|reflexivity].
Qed.
Theorem introduce G X Z P w K Y addr D p n k arg t l y b
 (go:forall J f t0 l0 u m T g h,ext G J f->
 derives J(reg(rx f X)(rn f Z)(rp f P)(ren f w)(ren f addr)t0 l0 u m T g h)->
 bd J(ren f p)(rn f(addr 4))u m->bd J(ren f p)(rn f n)(rn f t)(rn f l)->
 derives J(path(ren f p)(key(rn f(addr 4))u m)(key(rn f n)(rn f t)(rn f l)))->
 derives J(both(obs(rx f X))(rename_parameters f K)(rename_parameters f Y)(rn f(addr 0))(rn f(addr 1))(rn f D)(ren f p)(rn f n)(rn f k)(rn f arg)T(rn f t)(rn f l)(rn f y)(rn f b))):
 derives G(response X Z P w K Y addr D p n k arg t l y b).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?H::?C) _=>pose(J:=H::C);pose(f:=fun i=>7+i);pose(move:=ArithmeticSourceModelWitnesses.under_block 7 G(room X p)H);pose(data:=here C H)end.
 pose(start:=and_left _ _ _ (and_right _ _ _ data));pose(stop:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 eapply(go J f(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)move).
 - exact(and_left _ _ _ data).
 - split;[split;[exact(and_left _ _ _ start)|exact(and_left _ _ _ (and_right _ _ _ start))]|exact(and_right _ _ _ (and_right _ _ _ start))].
 - split;[split;[exact(and_left _ _ _ stop)|exact(and_left _ _ _ (and_right _ _ _ stop))]|exact(and_right _ _ _ (and_right _ _ _ stop))].
 - exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
Qed.
Theorem absent G X Z P w K Y addr D p n k arg t l y b (neg:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true y))):
 derives G(response X Z P w K Y addr D p n k arg t l y b).
Proof.
 apply introduce;intros J f t0 l0 u m T g h more reg0 start stop trace.
 apply ArithmeticDevelopedSelectedBetaQueries.absent;pose proof(more _ neg)as no;unfold Not in no;cbn[rename_formula]in no;
 rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no;exact no.
Qed.
Theorem use G X Z P w K Y addr D p n k arg t l y b t0 l0 u m T g h
 (parent:derives G(response X Z P w K Y addr D p n k arg t l y b))
 (record0:derives G(reg X Z P w addr t0 l0 u m T g h))
 (start:bd G p(addr 4)u m)(stop:bd G p n t l)(trace:derives G(path p(key(addr 4)u m)(key n t l))):
 derives G(both(obs X)K Y(addr 0)(addr 1)D p n k arg T t l y b).
Proof.
 pose(fields:=fun i=>nth i[t0;l0;u;m;T;g;h]Zero).
 pose(sig:=and_left _ _ _ (and_right _ _ _ record0)).
 pose(rk:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ record0)))).
 assert(old:forall i,derives G(Le(nth i[addr 0;addr 1;t0;T;l0]Zero)(room X p))).
 { intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound G Z(Succ(size X))Context _ i sig)|apply ArithmeticAdditionCancellation.extend_right]. }
 assert(grade:forall i,derives G(Le(nth i[Zero;addr 0;t0;l0;g;h]Zero)(room X p))).
 { intro i;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound G _ (Succ(carrier(obs X)))Context _ i rk)|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. }
 assert(bound:forall i,i<7->derives G(Le(fields i)(room X p))).
 { destruct start as [[sn su] sm];intros [|[|[|[|[|[|[|i]]]]]]] lim;try lia;
   first[exact(old 2)|exact(old 4)|exact(old 3)|exact(grade 4)|exact(grade 5)|
   eapply transitive;[first[exact su|exact sm]|eapply transitive;apply ArithmeticDigitBounds.extend_left]]. }
 pose proof(ArithmeticUniversalBlocks.assigned 7 G(room X p)_ fields bound parent)as req.
 rewrite point_sub,ArithmeticSelectedStampWitness.assign_lift,ArithmeticOffsetSubstitutionSetup.parameters_assign,!parameters_assign,!ArithmeticLocalAssignments.assign_up in req.
 erewrite(point_ext _ _ _ _ w _ _ _ addr _ _ p _ _ _ _ _ _ _ _ fields)in req;
 try(intro i;apply ArithmeticLocalAssignments.assign_up);try(intros i lim;apply ArithmeticLocalAssignments.assign_before;exact lim).
 eapply imp_elim;[exact req|]. destruct start as [[sn su] sm],stop as [[en et] el].
 unfold limits;repeat first[assumption|apply and_intro].
Qed.
End ArithmeticDevelopedPhysicalSourceQueries.
Print Assumptions ArithmeticDevelopedPhysicalSourceQueries.use.
