(** Query the price of the classifier after its actual substitution and
    read. Its original shape may be neutral. The inner query supplies
    the two observed component prices at the product endpoint. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedOccurrenceInduction ArithmeticDevelopedSweepPriceQuery
 ArithmeticCapturedBinderRows ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedVariable ArithmeticArgumentPruning
 ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticHereditaryNormalSetup
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax
 ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFactTransport ArithmeticCallSyntax ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedOccurrenceCopySweepCode ArithmeticRankedLookupInterfaces ArithmeticCapturedBetaEndpoint ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticPairDeductions ArithmeticRankStampNodes
 ArithmeticFusedSelectedQueryPolicy ArithmeticSubstitutionComposition ArithmeticDigitSubstitution ArithmeticDevelopedSpineSweepDemand ArithmeticTreeCodes.
Module ArithmeticDevelopedEndpointPriceQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation fs:=(nat->term).
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation srt:=(unary TSort). Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation price:=ArithmeticDevelopedSweepPriceQuery.query. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Definition room Q K:=Add(normal_bound Q)(Add(syntax_bound K)(normal_bound K)).
Definition point Q K Y E D p n k u U F L key (s:fs):=
 Imp(And(ty Q(Succ n)E U(srt(s 0)))(row K n k u U(s 1)(s 2)(s 3)))(price Y n D p n(s 3)F L key).
Definition query Q K Y E D p n k u U F L key:=ArithmeticBoundedQuantifierBlocks.alls 4(room Q K)
 (point(up_parameters 4 Q)(up_parameters 4 K)(up_parameters 4 Y)(up 4 E)(up 4 D)(rr(fun i=>4+i)p)(up 4 n)(up 4 k)(up 4 u)(up 4 U)(up 4 F)(up 4 L)(up 4 key)Var).
Lemma point_ext Q K Y E D p q n k u U F L key s z (eq:forall i,p i=q i)(sz:forall i,i<4->s i=z i):
 point Q K Y E D p n k u U F L key s=point Q K Y E D q n k u U F L key z.
Proof. unfold point;repeat rewrite sz by lia;f_equal;apply ArithmeticDevelopedSweepPriceQuery.query_ext;exact eq. Qed.
Lemma row_sub K n k u U raw h y f:subst_formula f(row K n k u U raw h y)=row(subst_parameters f K)(st f n)(st f k)(st f u)(st f U)(st f raw)(st f h)(st f y).
Proof. unfold row,ArithmeticTypedSourcePackets.read,ArithmeticNormalizedFacts.fact;cbn[subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma point_ren Q K Y E D p n k u U F L key s f:rename_formula f(point Q K Y E D p n k u U F L key s)=
 point(rename_parameters f Q)(rename_parameters f K)(rename_parameters f Y)(rn f E)(rn f D)(rr f p)(rn f n)(rn f k)(rn f u)(rn f U)(rn f F)(rn f L)(rn f key)(rr f s).
Proof. unfold point;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticCapturedBinderRows.row_ren,ArithmeticDevelopedSweepPriceQuery.query_ren;reflexivity. Qed.
Lemma point_sub Q K Y E D p n k u U F L key s f:subst_formula f(point Q K Y E D p n k u U F L key s)=
 point(subst_parameters f Q)(subst_parameters f K)(subst_parameters f Y)(st f E)(st f D)(ss f p)(st f n)(st f k)(st f u)(st f U)(st f F)(st f L)(st f key)(ss f s).
Proof. unfold point;cbn[subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticTypedVariable.unary_subst,row_sub,ArithmeticDevelopedSweepPriceQuery.query_sub;reflexivity. Qed.
Lemma query_ext Q K Y E D p q n k u U F L key(eq:forall i,p i=q i):query Q K Y E D p n k u U F L key=query Q K Y E D q n k u U F L key.
Proof. unfold query;f_equal;apply point_ext;[intro i;unfold rr;rewrite eq;reflexivity|reflexivity]. Qed.
Lemma query_ren Q K Y E D p n k u U F L key f:rename_formula f(query Q K Y E D p n k u U F L key)=
 query(rename_parameters f Q)(rename_parameters f K)(rename_parameters f Y)(rn f E)(rn f D)(rr f p)(rn f n)(rn f k)(rn f u)(rn f U)(rn f F)(rn f L)(rn f key).
Proof. unfold query;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply point_ext;
 [intro i;apply ArithmeticBoundedClauseSyntax.up_rename|intros i h;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h]. Qed.
Lemma query_sub Q K Y E D p n k u U F L key f:subst_formula f(query Q K Y E D p n k u U F L key)=
 query(subst_parameters f Q)(subst_parameters f K)(subst_parameters f Y)(st f E)(st f D)(ss f p)(st f n)(st f k)(st f u)(st f U)(st f F)(st f L)(st f key).
Proof. unfold query;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext;
 [intro i;apply ArithmeticGroundHornSyntax.lifted_up|intros i h;apply ArithmeticGroundHornSyntax.lifts_before;exact h]. Qed.
Lemma bounded_query Q K Y E D p n k u U F L key:bounded(query Q K Y E D p n k u U F L key).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,row,ArithmeticTypedSourcePackets.read,ArithmeticNormalizedFacts.fact;
 repeat first[apply ArithmeticDevelopedSweepPriceQuery.bounded_query|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition motive (Q K Y:parameters)(E D:term)(p:fs)(n k u:term):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e _ U _ F L key=>
  query(subst_parameters(env e)Q)(subst_parameters(env e)K)(subst_parameters(env e)Y)(st(env e)E)(st(env e)D)(ss(env e)p)(st(env e)n)(st(env e)k)(st(env e)u)U F L key)_ _ _ _).
 - intros;apply bounded_query.
 - intros e z d U a F L key eq;assert(rho:forall j,env e j=env z j)by(intro j;apply eq).
   assert(pm:forall P,subst_parameters(env e)P=subst_parameters(env z)P)by(intro P;apply map_parameters_ext;intro t;apply subst_term_ext;exact rho).
   rewrite !pm,!(subst_term_ext _ _ _ rho);apply query_ext;intro j;apply subst_term_ext;exact rho.
 - intros;rewrite query_ren;unfold rename_parameters,subst_parameters;rewrite !map_parameters_compose,!ArithmeticDigitSubstitution.rename_subst_term.
   repeat match goal with |-context[map_parameters (fun t=>rn ?f(st ?s t)) ?P]=>rewrite(map_parameters_ext P _ _ (fun t=>ArithmeticDigitSubstitution.rename_subst_term t f s))end.
   apply query_ext;intro j;apply ArithmeticDigitSubstitution.rename_subst_term.
 - intros;rewrite query_sub;unfold subst_parameters;rewrite !map_parameters_compose,!ArithmeticSubstitutionComposition.term_comp.
   repeat match goal with |-context[map_parameters (fun t=>st ?s(st ?r t)) ?P]=>rewrite(map_parameters_ext P _ _ (fun t=>ArithmeticSubstitutionComposition.term_comp t s r))end.
   apply query_ext;intro j;apply ArithmeticSubstitutionComposition.term_comp.
Defined.
Lemma evaluated Q K Y E D p n k u e f t U l F L y b(vars:forall j,env e j=Var(f j)):
 ArithmeticDevelopedSpineSweepDemand.result(motive Q K Y E D p n k u)e t U l F L y b=
 query(rename_parameters f Q)(rename_parameters f K)(rename_parameters f Y)(rn f E)(rn f D)(rr f p)(rn f n)(rn f k)(rn f u)U F L(pair y b).
Proof.
 change(query(subst_parameters(env e)Q)(subst_parameters(env e)K)(subst_parameters(env e)Y)(st(env e)E)(st(env e)D)(ss(env e)p)(st(env e)n)(st(env e)k)(st(env e)u)U F L(pair y b)=
  query(rename_parameters f Q)(rename_parameters f K)(rename_parameters f Y)(rn f E)(rn f D)(rr f p)(rn f n)(rn f k)(rn f u)U F L(pair y b)).
 assert(terms:forall v,st(env e)v=rn f v)by(intro v;rewrite(subst_term_ext v _ _ vars);apply ArithmeticSubstitutionComposition.term_variables).
 assert(pm:forall P,subst_parameters(env e)P=rename_parameters f P)by(intro P;apply map_parameters_ext;exact terms).
 rewrite !pm,!terms;apply query_ext;intro j;apply terms.
Qed.
Lemma introduce G Q K Y E D p n k u U F L key
 (go:forall J f cb raw h V,mv G J f->derives J(ty(rename_parameters f Q)(Succ(rn f n))(rn f E)(rn f U)(srt cb))->
 derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f U)raw h V)->
 derives J(price(rename_parameters f Y)(rn f n)(rn f D)(rr f p)(rn f n)V(rn f F)(rn f L)(rn f key))):
 derives G(query Q K Y E D p n k u U F L key).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?H::?B) _=>pose(J:=H::B);pose(h:=here B H);pose(ext:=ArithmeticSourceModelWitnesses.under_block 4 G(room Q K)H)end.
 exact(go J(fun i=>4+i)(Var 0)(Var 1)(Var 2)(Var 3)ext(and_left _ _ _ h)(and_right _ _ _ h)).
Qed.
Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Lemma introduce_at_output G Q K Y E D p n k u U F L y b
 (go:forall J f cb raw script A B a i c j y0 b0 ann body,mv G J f->
 derives J(ty(rename_parameters f Q)(Succ(rn f n))(rn f E)(rn f U)(srt cb))->
 derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f U)raw script(pi A B))->
 derives J(grades(rename_parameters f Y)(rn f n)(rn f D)A B a i c j)->
 derives J(Eq(rn f y)y0)->derives J(Eq(rn f b)b0)->derives J(Eq y0(lam ann body))->
 derives J(keeps(rr f p)(rn f n)(rn f F)(rn f L)y0 b0)->derives J(rd(pars(rr f p))(rn f n)y0 b0 i j)):
 derives G(query Q K Y E D p n k u U F L(pair y b)).
Proof.
 eapply introduce;intros J f cb raw script V more typed read.
 rewrite ArithmeticCallSyntax.pair_rename;eapply ArithmeticDevelopedSweepPriceQuery.introduce.
 intros I h y0 b0 A B a i c j ann body ext ey eb fired product prices keep.
 pose(g:=fun i=>h(f i));pose(both:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ more ext).
 pose proof(ext _ typed)as original;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticCapturedBetaEndpoint.model_comp in original.
 change(rn h(Succ(rn f n)))with(Succ(rn h(rn f n)))in original;rewrite !rename_term_comp in original.
 pose proof(ext _ read)as run;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in run.
 assert(actual:derives I(row(rename_parameters g K)(rn g n)(rn g k)(rn g u)(rn g U)(rn h raw)(rn h script)(pi A B))).
 { apply and_intro;[exact(and_left _ _ _ run)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ run)];repeat first[split|apply eq_reflexivity|exact product|exact tt]]. }
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in prices.
 rewrite !rename_term_comp in ey,eb,keep|-*.
 assert(same:forall j,rr h(rr f p)j=rr g p j)by(intro k0;exact(rename_term_comp(p k0)h f)).
 rewrite(ArithmeticFusedOccurrenceCopySweepCode.keeps_ext _ _ _ _ _ _ _ same)in keep.
 rewrite (rename_term_comp F h f),(rename_term_comp L h f) in keep.
 rewrite(ArithmeticFusedOccurrenceCopyInterface.reading_ext (pars(rr h(rr f p))) (pars(rr g p)) _ _ _ _ _ ltac:(intros [|[|[|z]]];unfold pars,ArithmeticUniformStampObservers.rank_size;repeat rewrite same;reflexivity)).
 exact(go I g(rn h cb)(rn h raw)(rn h script)A B a i c j y0 b0 ann body both original actual prices ey eb fired keep).
Qed.
Theorem use G Q K Y E D p n k u U F L key cb raw h V
 (rows:derives G(query Q K Y E D p n k u U F L key))(typed:derives G(ty Q(Succ n)E U(srt cb)))(run:derives G(row K n k u U raw h V)):
 derives G(price Y n D p n V F L key).
Proof.
 pose(v:=fun i=>nth i[cb;raw;h;V]Zero).
 pose(bound:=ArithmeticRankStampNodes.visible G Q(Succ n)E U(srt cb)3 typed).
 pose(rd:=and_right _ _ _ run).
 assert(cost:forall i,i<4->derives G(Le(v i)(room Q K))).
 { intros [|[|[|[|i]]]] small;try lia.
   - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact bound].
   - eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ Substitute[k;u;U;raw]3(and_left _ _ _ run)).
   - eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.ReadN [n;raw;h;V]2 rd).
   - eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[|apply ArithmeticDigitBounds.extend_left];exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.ReadN [n;raw;h;V]3 rd). }
 pose proof(ArithmeticUniversalBlocks.assigned 4 G(room Q K)_ v cost rows)as inst.
 rewrite point_sub,!parameters_assign,!ArithmeticLocalAssignments.assign_up in inst.
 rewrite(point_ext _ _ _ _ _ _ p _ _ _ _ _ _ _ _ v(fun j=>ArithmeticLocalAssignments.assign_up 4 v(p j))(fun i h=>ArithmeticLocalAssignments.assign_before 4 v i h))in inst.
 exact(imp_elim _ _ _ inst(and_intro _ _ _ typed run)).
Qed.
End ArithmeticDevelopedEndpointPriceQuery.
Print Assumptions ArithmeticDevelopedEndpointPriceQuery.use.
