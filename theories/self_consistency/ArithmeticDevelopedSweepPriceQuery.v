(** A bounded price request for both children of the actual marked pass.
    The same induction conclusion can be used at different product types
    and at the two different pairs of grades demanded by its caller. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticPairDeductions ArithmeticCallBounds ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyLabelledLambda
 ArithmeticRankedLookupInterfaces ArithmeticRankStampNodes ArithmeticUniformRankedNodes ArithmeticRankedOccurrenceInduction
 ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticDevelopedSpineSweepDemand ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming
 ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticDigitSubstitution ArithmeticUniversalBlocks ArithmeticSourceModelWitnesses
 ArithmeticFusedSelectedQueryPolicy ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticDomainSyntax.
Module ArithmeticDevelopedSweepPriceQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation fs:=(nat->term).
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation pi:=(binary TPi). Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env. Local Abbreviation lam:=(binary TLam).
Definition room Q key:=Add key(Add(normal_bound Q)(syntax_bound Q)).
(** The first two entries decode the physical result. The next two are
    the original product components, followed by their two sort/grade pairs and the returned lambda components. *)
Definition request Q N E (p:fs)n U t l key (s:fs):=
 And(Eq key(pair(s 0)(s 1)))(And(Eq(s 0)(lam(s 8)(s 9)))(And(Eq U(pi(s 2)(s 3)))
 (And(grades Q N E(s 2)(s 3)(s 4)(s 5)(s 6)(s 7))(keeps p n t l(s 0)(s 1))))).
Definition point Q N E p n U t l key (s:fs):=Imp(request Q N E p n U t l key s)(rd(pars p)n(s 0)(s 1)(s 5)(s 7)).
Definition query Q N E p n U t l key:=ArithmeticBoundedQuantifierBlocks.alls 10(room Q key)
 (point(up_parameters 10 Q)(up 10 N)(up 10 E)(rr(fun i=>10+i)p)(up 10 n)(up 10 U)(up 10 t)(up 10 l)(up 10 key)Var).
Lemma point_ext Q N E p q n U t l key s z (p0:forall i,p i=q i)(sz:forall i,i<10->s i=z i):
 point Q N E p n U t l key s=point Q N E q n U t l key z.
Proof.
 unfold point,request;repeat rewrite sz by lia.
 rewrite(ArithmeticFusedOccurrenceCopySweepCode.keeps_ext p q _ _ _ _ _ p0).
 f_equal;apply ArithmeticFusedOccurrenceCopyInterface.reading_ext;intros [|[|[|i]]];unfold pars,ArithmeticUniformStampObservers.rank_size;repeat rewrite p0;reflexivity.
Qed.
Lemma grades_sub Q N E A B a i b j f:subst_formula f(grades Q N E A B a i b j)=grades(subst_parameters f Q)(st f N)(st f E)(st f A)(st f B)(st f a)(st f i)(st f b)(st f j).
Proof. unfold grades,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number;cbn[subst_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma point_ren Q N E p n U t l key s f:rename_formula f(point Q N E p n U t l key s)=point(rename_parameters f Q)(rn f N)(rn f E)(rr f p)(rn f n)(rn f U)(rn f t)(rn f l)(rn f key)(rr f s).
Proof.
 unfold point,request;cbn[rename_formula];rewrite ArithmeticCallSyntax.pair_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticRankedLookupInterfaces.grades_ren,
 ArithmeticFusedOccurrenceCopySweepCode.keeps_ren,ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 f_equal;apply ArithmeticFusedOccurrenceCopyInterface.reading_ext;intros [|[|[|i]]];unfold pars,rr;try reflexivity;apply ArithmeticUniformStampObservers.rank_ren.
Qed.
Lemma point_sub Q N E p n U t l key s f:subst_formula f(point Q N E p n U t l key s)=point(subst_parameters f Q)(st f N)(st f E)(ss f p)(st f n)(st f U)(st f t)(st f l)(st f key)(ss f s).
Proof.
 unfold point,request;cbn[subst_formula];rewrite ArithmeticCallSyntax.pair_subst,!ArithmeticContextInsertionSyntax.binary_subst,grades_sub,
 ArithmeticFusedOccurrenceCopySweepCode.keeps_sub,ArithmeticFusedOccurrenceCopyInterface.reading_sub.
 f_equal;apply ArithmeticFusedOccurrenceCopyInterface.reading_ext;intros [|[|[|i]]];unfold pars,ss;try reflexivity;apply ArithmeticUniformSweepActions.rank_sub.
Qed.
Lemma query_ext Q N E p q n U t l key(eq:forall i,p i=q i):query Q N E p n U t l key=query Q N E q n U t l key.
Proof. unfold query;f_equal;apply point_ext;[intro i;unfold rr;rewrite eq;reflexivity|reflexivity]. Qed.
Lemma query_ren Q N E p n U t l key f:rename_formula f(query Q N E p n U t l key)=query(rename_parameters f Q)(rn f N)(rn f E)(rr f p)(rn f n)(rn f U)(rn f t)(rn f l)(rn f key).
Proof. unfold query;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;f_equal;apply point_ext;
 [intro i;apply ArithmeticBoundedClauseSyntax.up_rename|intros i h;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h]. Qed.
Lemma query_sub Q N E p n U t l key f:subst_formula f(query Q N E p n U t l key)=query(subst_parameters f Q)(st f N)(st f E)(ss f p)(st f n)(st f U)(st f t)(st f l)(st f key).
Proof. unfold query;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext;
 [intro i;apply ArithmeticGroundHornSyntax.lifted_up|intros i h;apply ArithmeticGroundHornSyntax.lifts_before;exact h]. Qed.
Lemma bounded_query Q N E p n U t l key:bounded(query Q N E p n U t l key).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,request,grades,ArithmeticWorkerBodyLabelledLambda.sorted;repeat first[apply ArithmeticFusedOccurrenceCopyInterface.reading_bounded|apply ArithmeticFusedOccurrenceCopySweepCode.keeps_bounded|apply ArithmeticBoundedQuantifierBlocks.exists_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor].
Qed.
Definition motive (Q:parameters)(N E:term)(p:fs)(n:term):ArithmeticRankedOccurrenceInduction.motive.
Proof.
 refine(ArithmeticRankedOccurrenceInduction.Motive(fun e _ U _ t l key=>query(subst_parameters(env e)Q)(st(env e)N)(st(env e)E)(ss(env e)p)(st(env e)n)U t l key)_ _ _ _).
 - intros;apply bounded_query.
 - intros e z d U a t l key eq;assert(rho:forall j,env e j=env z j)by(intro j;apply eq).
   assert(pm:subst_parameters(env e)Q=subst_parameters(env z)Q)by(apply map_parameters_ext;intro u;apply subst_term_ext;exact rho).
   rewrite pm,!(subst_term_ext _ _ _ rho);apply query_ext;intro j;apply subst_term_ext;exact rho.
 - intros;rewrite query_ren;unfold rename_parameters,subst_parameters;rewrite map_parameters_compose,!ArithmeticDigitSubstitution.rename_subst_term;match goal with |-query ?A _ _ _ _ _ _ _ _=query ?B _ _ _ _ _ _ _ _=>assert(eq:A=B)by(apply map_parameters_ext;intro u;apply ArithmeticDigitSubstitution.rename_subst_term);rewrite eq end;apply query_ext;intro i;apply ArithmeticDigitSubstitution.rename_subst_term.
 - intros;rewrite query_sub;unfold subst_parameters;rewrite map_parameters_compose,!ArithmeticSubstitutionComposition.term_comp.
   match goal with |-query ?A _ _ _ _ _ _ _ _=query ?B _ _ _ _ _ _ _ _=>assert(eq:A=B)by(apply map_parameters_ext;intro u;apply ArithmeticSubstitutionComposition.term_comp);rewrite eq end.
   apply query_ext;intro i;apply ArithmeticSubstitutionComposition.term_comp.
Defined.
Lemma evaluated Q N E p n e f t U l F L y b (vars:forall j,env e j=Var(f j)):
 ArithmeticDevelopedSpineSweepDemand.result(motive Q N E p n)e t U l F L y b=
 query(rename_parameters f Q)(rn f N)(rn f E)(rr f p)(rn f n)U F L(pair y b).
Proof.
 change(query(subst_parameters(env e)Q)(st(env e)N)(st(env e)E)(ss(env e)p)(st(env e)n)U F L(pair y b)=query(rename_parameters f Q)(rn f N)(rn f E)(rr f p)(rn f n)U F L(pair y b)).
 assert(terms:forall u,st(env e)u=rn f u)by(intro u;rewrite(subst_term_ext u _ _ vars);apply ArithmeticSubstitutionComposition.term_variables).
 assert(pm:subst_parameters(env e)Q=rename_parameters f Q)by(apply map_parameters_ext;exact terms).
 rewrite pm,!terms;apply query_ext;intro k;apply terms.
Qed.
Lemma introduce G Q N E p n U t l y b
 (go:forall J f y0 b0 A B c i d j ann body,mv G J f->derives J(Eq(rn f y)y0)->derives J(Eq(rn f b)b0)->derives J(Eq y0(lam ann body))->derives J(Eq(rn f U)(pi A B))->
 derives J(grades(rename_parameters f Q)(rn f N)(rn f E)A B c i d j)->derives J(keeps(rr f p)(rn f n)(rn f t)(rn f l)y0 b0)->
 derives J(rd(pars(rr f p))(rn f n)y0 b0 i j)):
 derives G(query Q N E p n U t l(pair y b)).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(f:=fun i=>10+i);pose(h:=here K H);pose(ext:=ArithmeticSourceModelWitnesses.under_block 10 G(room Q(pair y b))H)end.
 pose(e:=and_left _ _ _ h);unfold up in e;rewrite ArithmeticCallSyntax.pair_rename in e.
 pose(ey:=ArithmeticPairDeductions.first _ _ _ _ _ e);pose(eb:=ArithmeticPairDeductions.second _ _ _ _ _ e).
 pose(w:=and_right _ _ _ h);pose(a:=and_right _ _ _ w);pose(c:=and_right _ _ _ a).
 exact(go J f(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 9)ext ey eb(and_left _ _ _ w)(and_left _ _ _ a)(and_left _ _ _ c)(and_right _ _ _ c)).
Qed.
Theorem use G Q N E p n U t l y b A B c i d j ann body (rows:derives G(query Q N E p n U t l(pair y b)))
 (head:derives G(Eq y(lam ann body)))(ty:derives G(Eq U(pi A B)))(price:derives G(grades Q N E A B c i d j))(pass:derives G(keeps p n t l y b)):derives G(rd(pars p)n y b i j).
Proof.
 pose(v:=fun k=>nth k[y;b;A;B;c;i;d;j;ann;body]Zero);pose(k0:=pair y b).
 pose(dom:=and_left _ _ _ price);pose(cod:=and_right _ _ _ price).
 assert(phys:forall x,derives G(Le x k0)->derives G(Le x(room Q k0)))by(intros x h;eapply transitive;[exact h|apply ArithmeticAdditionCancellation.extend_right]).
 assert(typed:forall x,derives G(Le x(normal_bound Q))->derives G(Le x(room Q k0)))by(intros x h;eapply transitive;[exact h|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]).
 assert(syn:forall x,derives G(Le x(syntax_bound Q))->derives G(Le x(room Q k0)))by(intros x h;eapply transitive;[exact h|eapply transitive;apply ArithmeticDigitBounds.extend_left]).
 assert(small:forall k,k<10->derives G(Le(v k)(room Q k0))).
 { intros [|[|[|[|[|[|[|[|[|[|k]]]]]]]]]] h;try lia.
   - apply phys,ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
   - apply phys,ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
   - apply typed;exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ dom)).
   - apply typed;exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2(and_left _ _ _ cod)).
   - apply syn,ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ Natural[c;i]0(and_right _ _ _ dom)).
   - apply syn,ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ Natural[c;i]1(and_right _ _ _ dom)).
   - apply syn,ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ Natural[d;j]0(and_right _ _ _ cod)).
   - apply syn,ArithmeticDiscreteOrder.reflects;exact(ArithmeticCheckerFacts.field_bound _ _ _ Natural[d;j]1(and_right _ _ _ cod)).
   - apply phys;eapply transitive;[eapply right_equality;[apply symmetry;exact head|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound].
   - apply phys;eapply transitive;[eapply right_equality;[apply symmetry;exact head|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound]|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]. }
 pose proof(ArithmeticUniversalBlocks.assigned 10 G(room Q k0)_ v small rows)as instantiated.
 rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up in instantiated.
 rewrite(point_ext _ _ _ _ p _ _ _ _ _ _ v (fun k=>ArithmeticLocalAssignments.assign_up 10 v(p k))(fun i h=>ArithmeticLocalAssignments.assign_before 10 v i h))in instantiated.
 eapply imp_elim;[exact instantiated|apply and_intro;[apply eq_reflexivity|apply and_intro;[exact head|apply and_intro;[exact ty|apply and_intro;assumption]]]].
Qed.
End ArithmeticDevelopedSweepPriceQuery.
Print Assumptions ArithmeticDevelopedSweepPriceQuery.use.
