(** Every physical sweep of an original signed subject preserves the entire marked tree. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticLiftedPassComparisonSyntax ArithmeticLiftedPassCases ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormalSetup ArithmeticFusedZeroHead ArithmeticNormalInversion ArithmeticFactTransport ArithmeticStrongInduction
 ArithmeticSourceModelWitnesses ArithmeticCallCongruence ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedNormalMarkedPass ArithmeticDevelopedRegisteredLeaf ArithmeticFusedSelectedTypedMarkView
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticSelectedStampWitness ArithmeticPairDeductions
 ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedRegisteredOperator ArithmeticRankedRedexProgram ArithmeticCallSyntax ArithmeticTreeCodes.
Module ArithmeticDevelopedSignedMarkedPass.
Import StructuralCodes ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation equal:=ArithmeticLiftedPassComparisonSyntax.equal. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation size:=ArithmeticFusedSelectedTypedMark.size. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation raw Z V n D t T l:=(ArithmeticCheckerFacts.fact Z(Succ V)Context[n;D;t;T;l]).
Definition point Z V p t n D T l u a:=Imp(raw Z V n D t T l)(Imp(seen p n t l u a)(equal t l u a)).
Definition row Z V (p:nat->term)t:=alls 6(Add V(p 0))(point(up 6 Z)(up 6 V)(rr(fun i=>6+i)p)(up 6 t)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property Z V p:=row(shift_term Z)(shift_term V)(rr S p)(Var 0).
Definition prior Z V p t:=before(property Z V p)t.
Lemma point_ext Z V p q t n D T l u a (E:forall i,p i=q i):point Z V p t n D T l u a=point Z V q t n D T l u a.
Proof. unfold point,seen;rewrite !(E 0),!(E 1);reflexivity. Qed.
Lemma point_ren Z V p t n D T l u a f:rename_formula f(point Z V p t n D T l u a)=point(rn f Z)(rn f V)(rr f p)(rn f t)(rn f n)(rn f D)(rn f T)(rn f l)(rn f u)(rn f a).
Proof. unfold point,seen,equal;cbn[rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,ArithmeticLiftedPassProgram.fact_ren;reflexivity. Qed.
Lemma point_sub Z V p t n D T l u a f:subst_formula f(point Z V p t n D T l u a)=point(st f Z)(st f V)(ss f p)(st f t)(st f n)(st f D)(st f T)(st f l)(st f u)(st f a).
Proof. unfold point,seen,equal;cbn[subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticLiftedPassProgram.fact_sub;reflexivity. Qed.
Lemma row_bounded Z V p t:bounded(row Z V p t).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;constructor]]. Qed.
Lemma row_ext Z V p q t (E:forall i,p i=q i):row Z V p t=row Z V q t.
Proof. unfold row;rewrite(E 0);f_equal;apply point_ext;intro i;unfold rr;rewrite E;reflexivity. Qed.
Lemma row_ren Z V p t f:rename_formula f(row Z V p t)=row(rn f Z)(rn f V)(rr f p)(rn f t).
Proof. unfold row;rewrite all_block_rename,point_ren,!up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma row_sub Z V p t f:subst_formula f(row Z V p t)=row(st f Z)(st f V)(ss f p)(st f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma property_inst Z V p t:inst t(property Z V p)=row Z V p t.
Proof. unfold property,inst;rewrite row_sub,!instantiate_shift_term;apply row_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_ren Z V p f:rename_formula(lift_rename f)(property Z V p)=property(rn f Z)(rn f V)(rr f p).
Proof. unfold property;rewrite row_ren,!rename_shift;apply row_ext;intro i;apply rename_shift. Qed.
Lemma prior_ren Z V p t f:rename_formula f(prior Z V p t)=prior(rn f Z)(rn f V)(rr f p)(rn f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Lemma use G Z V p n D t T l u a (all:derives G(row Z V p t))(node:derives G(raw Z V n D t T l))(edge:derives G(seen p n t l u a)):derives G(equal t l u a).
Proof.
 assert(seat:forall i,derives G(Le(nth i[n;D;t;T;l]Zero)(Add V(p 0))))by(intro i;eapply transitive;[apply reflects;exact(ArithmeticCheckerFacts.field_bound G Z(Succ V)Context[n;D;t;T;l]i node)|apply ArithmeticAdditionCancellation.extend_right]).
 assert(bound:forall i,derives G(Le(nth i[n;t;l;u;a]Zero)(Add V(p 0))))by(intro i;eapply transitive;[apply reflects;exact(ArithmeticCheckerFacts.field_bound G(p 1)(Succ(p 0))Shift[n;t;l;u;a]i edge)|apply ArithmeticDigitBounds.extend_left]).
 pose(s:=fun i=>nth i[a;u;l;T;D;n]Zero).
 assert(fit:forall i,i<6->derives G(Le(s i)(Add V(p 0))))by(intros [|[|[|[|[|[|i]]]]]] h;try lia;first[exact(bound 4)|exact(bound 3)|exact(bound 2)|exact(seat 3)|exact(seat 1)|exact(bound 0)]).
 pose proof(assigned 6 G _ _ s fit all)as r;rewrite point_sub,!assign_up,(point_ext _ _ _ p _ _ _ _ _ _ _ (fun i=>assign_up 6 s(p i)))in r;exact(imp_elim _ _ _ (imp_elim _ _ _ r node)edge).
Qed.
Local Definition tag (b:bool):=if b then TLam else TPi.
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation source:=ArithmeticLiftedPassProgram.source. Local Abbreviation old:=ArithmeticLiftedPassProgram.old.
Local Abbreviation dest:=ArithmeticLiftedPassProgram.dest. Local Abbreviation label:=ArithmeticLiftedPassProgram.label.
Local Abbreviation obs0:=ArithmeticLiftedPassCases.observations.
Local Abbreviation binder:=ArithmeticLiftedPassProgram.Binder.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|apply symmetry;assumption|exact tt].
Lemma binder_fixed G X Z p t b s D T (table:derives G(chart X Z))(ih:derives G(prior Z(size X)p t))
 (src:derives G(Eq(source(binder b)s)t))(node:derives G(signed X Z(s 0)D(source(binder b)s)T(old(binder b)s)))
 (edges:derives G(obs0 p(binder b)s)):derives G(equal(source(binder b)s)(old(binder b)s)(dest(binder b)s)(label(binder b)s)).
Proof.
 pose proof(and_left _ _ _ edges)as left;pose proof(and_right _ _ _ edges)as right.
 pose proof(ArithmeticPrefixRules.use_row _ _ t(s 1)ih(right_equality _ _ _ _ src(ArithmeticBinaryConstructors.first_bound G(tag b)(s 1)(s 2))))as l0.
 pose proof(ArithmeticPrefixRules.use_row _ _ t(s 2)ih(right_equality _ _ _ _ src(ArithmeticBinaryConstructors.second_bound G(tag b)(s 1)(s 2))))as r0.
 rewrite property_inst in l0,r0.
 eapply(ArithmeticFusedSelectedTypedMarkView.binder G X Z b(s 0)D(s 1)(s 2)T(old(binder b)s)_ table node).
 intros J f a i g W al bl more mark _ _ ann body.
 cbn[old]in mark;unfold stamp in mark;rewrite !ArithmeticCallSyntax.pair_rename in mark.
 pose(labels:=ArithmeticPairDeductions.second _ _ _ _ _ mark);pose(annmark:=ArithmeticPairDeductions.first _ _ _ _ _ labels);pose(bodymark:=ArithmeticPairDeductions.second _ _ _ _ _ labels).
 pose proof(more _ l0)as l1;pose proof(more _ r0)as r1;rewrite row_ren,ArithmeticFusedSelectedTypedMark.size_ren in l1,r1.
 change(derives G(seen p(s 0)(s 1)(s 3)(s 7)(s 9)))in left.
 change(derives G(seen p(Succ(s 0))(s 2)(s 4)(s 8)(s 10)))in right.
 pose proof(more _ left)as le0;pose proof(more _ right)as re0;unfold seen in le0,re0;rewrite ArithmeticLiftedPassProgram.fact_ren in le0,re0.
 assert(ann0:derives J(signed(rx f X)(rn f Z)(rn f(s 0))(rn f D)(rn f(s 1))(unary TSort a)(rn f(s 3))))by(eapply ArithmeticFactTransport.transport;[|exact ann];eqs).
 assert(body0:derives J(signed(rx f X)(rn f Z)(Succ(rn f(s 0)))(binary GExtend(rn f D)(rn f(s 1)))(rn f(s 2))W(rn f(s 4))))by(eapply ArithmeticFactTransport.transport;[|exact body];eqs).
 pose(lf:=use _ _ _ _ _ _ _ _ _ _ _ l1 ann0 le0);pose(rt:=use _ _ _ _ _ _ _ _ _ _ _ r1 body0 re0).
 cbn[equal rename_formula source old dest label];rewrite !ArithmeticBinaryConstructors.binary_rename;unfold stamp;rewrite !ArithmeticCallSyntax.pair_rename.
 apply and_intro;[apply ArithmeticBinaryConstructors.binary_equal;[exact(and_left _ _ _ lf)|exact(and_left _ _ _ rt)]|
 apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[exact(and_right _ _ _ lf)|exact(and_right _ _ _ rt)]]].
Qed.
Lemma step G X Z p n D t T l u a (ok:derives G(conditions(obs X)))(table:derives G(chart X Z))(tables:derives G(grid p))
 (ih:derives G(prior Z(size X)p t))(signed0:derives G(signed X Z n D t T l))(edge:derives G(seen p n t l u a)):derives G(equal t l u a).
Proof.
 eapply(ArithmeticLiftedPassCases.invert G p n t l u a _ tables edge);intros J f more k s en et el eu ea edges.
 pose proof(more _ ih)as base;rewrite prior_ren,ArithmeticFusedSelectedTypedMark.size_ren in base.
 pose proof(more _ signed0)as orig;rewrite ArithmeticFusedSelectedTypedMark.row_ren in orig.
 pose proof(more _ table)as tab;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in tab.
 assert(node:derives J(signed(rx f X)(rn f Z)(s 0)(rn f D)(source k s)(rn f T)(old k s)))by(eapply ArithmeticFactTransport.transport;[|exact orig];eqs).
 assert(appcase:derives J(ArithmeticFusedOccurrenceCopyHead.shape false(rn f t))->derives J(equal(rn f t)(rn f l)(rn f u)(rn f a))).
 { intros app0;pose(norm:=ArithmeticDevelopedRegisteredLeaf.app_normal _ _ _ _ _ _ _ _ tab orig app0).
   eapply(ArithmeticDevelopedNormalMarkedPass.fixed J(obs(rx f X))(rr f p)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a));[| |exact norm|].
   - pose proof(more _ ok)as m;rewrite conditions_rename in m;exact m.
   - pose proof(more _ tables)as g;unfold grid in g;rewrite ArithmeticLiftedPassProgram.model_ren in g;exact g.
   - pose proof(more _ edge)as e;unfold seen in e;rewrite ArithmeticLiftedPassProgram.fact_ren in e;exact e. }
 destruct k as [leaf|b|head|].
 - apply and_intro;eapply transitivity;[apply symmetry;exact et|exact eu|apply symmetry;exact el|exact ea].
 - pose(id:=binder_fixed J(rx f X)(rn f Z)(rr f p)(rn f t)b s(rn f D)(rn f T)tab base et node edges).
   apply and_intro;[eapply transitivity;[apply symmetry;exact et|eapply transitivity;[exact(and_left _ _ _ id)|exact eu]]|
   eapply transitivity;[apply symmetry;exact el|eapply transitivity;[exact(and_right _ _ _ id)|exact ea]]].
 - exact(appcase(ArithmeticFusedOccurrenceCopyHead.shape_at J false(rn f t)(s 1)(s 2)(symmetry _ _ _ et))).
 - exact(appcase(ArithmeticFusedOccurrenceCopyHead.shape_at J false(rn f t)(s 1)(s 2)(symmetry _ _ _ et))).
Qed.
Lemma at_row G X Z p t (ok:derives G(conditions(obs X)))(table:derives G(chart X Z))(tables:derives G(grid p))
 (ih:derives G(prior Z(size X)p t)):derives G(row Z(size X)p t).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose(f:=fun i=>6+i);pose(w:=Add(size X)(p 0)).
 pose proof(push 6 w G _ ok)as cfg;unfold raise in cfg;rewrite conditions_rename in cfg.
 pose proof(push 6 w G _ tables)as tab;unfold raise,grid in tab;rewrite ArithmeticLiftedPassProgram.model_ren in tab.
 pose proof(push 6 w G _ table)as chart0;unfold raise in chart0;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in chart0.
 pose proof(push 6 w G _ ih)as base;unfold raise in base;rewrite prior_ren,ArithmeticFusedSelectedTypedMark.size_ren in base.
 eapply(step _ (rx f X)(rn f Z)(rr f p)(Var 5)(Var 4)(up 6 t)(Var 3)(Var 2)(Var 1)(Var 0));[do 2 apply under;exact cfg|do 2 apply under;exact chart0|do 2 apply under;exact tab|do 2 apply under;exact base| |apply here].
 apply under;unfold signed;rewrite <-ArithmeticFusedSelectedTypedMark.size_ren;apply here.
Qed.
Theorem fixed G X Z p n D t T l u a (ok:derives G(conditions(obs X)))(table:derives G(chart X Z))(tables:derives G(grid p))
 (node:derives G(signed X Z n D t T l))(edge:derives G(seen p n t l u a)):derives G(equal t l u a).
Proof.
 assert(all:derives G(All(property Z(size X)p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|apply all_intro,imp_intro].
   match goal with |-derives ?K _=>change (derives K (row(rn S Z)(rn S(size X))(rr S p)(Var 0))) end;rewrite ArithmeticFusedSelectedTypedMark.size_ren.
   eapply(at_row _ (rx S X)(rn S Z)(rr S p)(Var 0)).
   - pose proof(renaming _ _ S ok)as cfg;rewrite conditions_rename in cfg;apply under;exact cfg.
   - pose proof(renaming _ _ S table)as chart0;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in chart0;apply under;exact chart0.
   - pose proof(renaming _ _ S tables)as tab;unfold grid in tab;rewrite ArithmeticLiftedPassProgram.model_ren in tab;apply under;exact tab.
   - unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite property_ren,ArithmeticFusedSelectedTypedMark.size_ren;apply here. }
 pose proof(all_elim G _ t all)as r;rewrite property_inst in r;exact(use _ _ _ _ _ _ _ _ _ _ _ r node edge).
Qed.
Theorem at_operator G X Z p n D t T l u a (ok:derives G(conditions(obs X)))(tables:derives G(grid p))
 (start:derives G(ArithmeticDevelopedRegisteredOperator.operator X Z n D t T l))(edge:derives G(seen p n t l u a)):
 derives G(ArithmeticDevelopedRegisteredOperator.operator X Z n D u T a).
Proof.
 pose(c:=and_left _ _ _ start);pose(node:=and_right _ _ _ start);pose(id:=fixed G X Z p n D t T l u a ok c tables node edge).
 apply and_intro;[exact c|]. pose(term0:=and_left _ _ _ id);pose(mark:=and_right _ _ _ id).
 eapply ArithmeticFactTransport.transport;[|exact node];eqs.
Qed.
End ArithmeticDevelopedSignedMarkedPass.
Print Assumptions ArithmeticDevelopedSignedMarkedPass.fixed.
Print Assumptions ArithmeticDevelopedSignedMarkedPass.at_operator.
