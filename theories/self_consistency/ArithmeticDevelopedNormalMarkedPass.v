(** A successful marked pass on a normal term preserves its entire stamp. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticLiftedPassComparisonSyntax ArithmeticLiftedPassCases ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormalSetup ArithmeticFusedZeroHead ArithmeticNormalInversion ArithmeticFactTransport ArithmeticStrongInduction
 ArithmeticSourceModelWitnesses ArithmeticCallCongruence ArithmeticBinaryConstructors.
Module ArithmeticDevelopedNormalMarkedPass.
Import StructuralCodes ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation equal:=ArithmeticLiftedPassComparisonSyntax.equal. Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition point M p t n l u a:=Imp(nf M n t)(Imp(seen p n t l u a)(equal t l u a)).
Definition row M (p:nat->term)t:=alls 4(p 0)(point(up_parameters 4 M)(rr(fun i=>4+i)p)(up 4 t)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property M p:=row(rename_parameters S M)(rr S p)(Var 0).
Definition prior M p t:=before(property M p)t.
Lemma point_ext M p q t n l u a (E:forall i,p i=q i):point M p t n l u a=point M q t n l u a.
Proof. unfold point,seen;rewrite !(E 0),!(E 1);reflexivity. Qed.
Lemma point_ren M p t n l u a f:rename_formula f(point M p t n l u a)=point(rename_parameters f M)(rr f p)(rn f t)(rn f n)(rn f l)(rn f u)(rn f a).
Proof. unfold point,seen,equal;cbn[rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticLiftedPassProgram.fact_ren;reflexivity. Qed.
Lemma point_sub M p t n l u a f:subst_formula f(point M p t n l u a)=point(subst_parameters f M)(ss f p)(st f t)(st f n)(st f l)(st f u)(st f a).
Proof. unfold point,seen,equal;cbn[subst_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticLiftedPassProgram.fact_sub;reflexivity. Qed.
Lemma row_bounded M p t:bounded(row M p t).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and;constructor]]. Qed.
Lemma row_ext M p q t (E:forall i,p i=q i):row M p t=row M q t.
Proof. unfold row;rewrite(E 0);f_equal;apply point_ext;intro i;unfold rr;rewrite E;reflexivity. Qed.
Lemma row_ren M p t f:rename_formula f(row M p t)=row(rename_parameters f M)(rr f p)(rn f t).
Proof. unfold row;rewrite all_block_rename,point_ren,up_parameters_rename,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma row_sub M p t f:subst_formula f(row M p t)=row(subst_parameters f M)(ss f p)(st f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma property_inst M p t:inst t(property M p)=row M p t.
Proof. unfold property,inst;rewrite row_sub,parameters_inst;apply row_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_ren M p f:rename_formula(lift_rename f)(property M p)=property(rename_parameters f M)(rr f p).
Proof. unfold property;rewrite row_ren,parameters_shift;apply row_ext;intro i;apply rename_shift. Qed.
Lemma prior_ren M p t f:rename_formula f(prior M p t)=prior(rename_parameters f M)(rr f p)(rn f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Lemma use G M p n t l u a (all:derives G(row M p t))(normal:derives G(nf M n t))(op:derives G(seen p n t l u a)):derives G(equal t l u a).
Proof.
 assert(bound:forall i,derives G(Le(nth i[n;t;l;u;a]Zero)(p 0)))by(intro i;apply reflects;exact(ArithmeticCheckerFacts.field_bound G(p 1)(Succ(p 0))Shift[n;t;l;u;a]i op)).
 pose(s:=fun i=>nth i[a;u;l;n]Zero).
 assert(fit:forall i,i<4->derives G(Le(s i)(p 0)))by(intros [|[|[|[|i]]]] h;try lia;first[exact(bound 4)|exact(bound 3)|exact(bound 2)|exact(bound 0)]).
 pose proof(assigned 4 G _ _ s fit all)as r;rewrite point_sub,parameters_assign,assign_up,(point_ext _ _ p _ _ _ _ _ (fun i=>assign_up 4 s(p i)))in r;exact(imp_elim _ _ _ (imp_elim _ _ _ r normal)op).
Qed.
Lemma children G M p t q n f x l r y z A B (ok:derives G(conditions M))(ih:derives G(prior M p t))
 (src:derives G(Eq(binary(ArithmeticBinaryConstructors.tag q)f x)t))(norm:derives G(nf M n(binary(ArithmeticBinaryConstructors.tag q)f x)))
 (lhs:derives G(seen p n f l y A))(rhs:derives G(seen p(ArithmeticBinaryConstructors.next q n)x r z B)):
 derives G(And(equal f l y A)(equal x r z B)).
Proof.
 pose(fn:=ArithmeticFusedZeroHead.first _ _ _ _ _ _ ok norm);pose(arg:=ArithmeticFusedZeroHead.second _ _ _ _ _ _ ok norm).
 pose(lf:=ArithmeticOrderDeductions.right_equality _ _ _ _ src(ArithmeticBinaryConstructors.first_bound G _ f x)).
 pose(rt:=ArithmeticOrderDeductions.right_equality _ _ _ _ src(ArithmeticBinaryConstructors.second_bound G _ f x)).
 pose proof(ArithmeticPrefixRules.use_row G _ t f ih lf)as l0;pose proof(ArithmeticPrefixRules.use_row G _ t x ih rt)as r0;rewrite property_inst in l0,r0.
 exact(and_intro _ _ _ (use _ _ _ _ _ _ _ _ l0 fn lhs)(use _ _ _ _ _ _ _ _ r0 arg rhs)).
Qed.
Local Abbreviation source:=ArithmeticLiftedPassProgram.source. Local Abbreviation old:=ArithmeticLiftedPassProgram.old.
Local Abbreviation dest:=ArithmeticLiftedPassProgram.dest. Local Abbreviation label:=ArithmeticLiftedPassProgram.label.
Local Abbreviation observations:=ArithmeticLiftedPassCases.observations.
Local Ltac bind_result c:=
 apply and_intro;[apply ArithmeticBinaryConstructors.binary_equal;[exact(and_left _ _ _ (and_left _ _ _ c))|exact(and_left _ _ _ (and_right _ _ _ c))]|
 apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[exact(and_right _ _ _ (and_left _ _ _ c))|exact(and_right _ _ _ (and_right _ _ _ c))]]].
Lemma at_node G M p t k s (ok:derives G(conditions M))(ih:derives G(prior M p t))(src:derives G(Eq(source k s)t))
 (normal:derives G(nf M(s 0)(source k s)))(edges:derives G(observations p k s)):derives G(equal(source k s)(old k s)(dest k s)(label k s)).
Proof.
 destruct k as [leaf|b|head|].
 - apply and_intro;apply eq_reflexivity.
 - destruct b.
   + pose(c:=children G M p t ArithmeticBinaryConstructors.LamNode(s 0)(s 1)(s 2)(s 3)(s 4)(s 7)(s 8)(s 9)(s 10)ok ih src normal(and_left _ _ _ edges)(and_right _ _ _ edges));bind_result c.
   + pose(c:=children G M p t ArithmeticBinaryConstructors.PiNode(s 0)(s 1)(s 2)(s 3)(s 4)(s 7)(s 8)(s 9)(s 10)ok ih src normal(and_left _ _ _ edges)(and_right _ _ _ edges));bind_result c.
 - pose(c:=children G M p t ArithmeticBinaryConstructors.AppNode(s 0)(s 1)(s 2)(s 3)(s 4)(ArithmeticLiftedPassProgram.function(ArithmeticLiftedPassProgram.Keep head)s)(s 8)(s 9)(s 10)ok ih src normal(and_left _ _ _ edges)(and_right _ _ _ edges));bind_result c.
 - pose(c:=children G M p t ArithmeticBinaryConstructors.AppNode(s 0)(s 1)(s 2)(s 3)(s 4)(binary TLam(s 7)(s 11))(s 8)(ArithmeticLiftedPassProgram.function_label ArithmeticLiftedPassProgram.Beta s)(s 10)ok ih src normal(and_left _ _ _ edges)(and_left _ _ _ (and_right _ _ _ edges))).
   pose(fn:=and_left _ _ _ (and_left _ _ _ c));pose(atom:=and_left _ _ _ (ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.AppNode(s 0)(s 1)(s 2)ok normal)).
   apply false_elim;eapply(ArithmeticNormalInversion.atomic_no_lambda G _ _ _ _ _(s 0)(s 7)(s 11)(normal_model _ _ ok)).
   eapply ArithmeticFactTransport.transport;[|exact atom];repeat first[split|apply eq_reflexivity|exact fn|exact tt].
Qed.
Lemma step G M p n t l u a (ok:derives G(conditions M))(tables:derives G(grid p))(ih:derives G(prior M p t))
 (normal:derives G(nf M n t))(edge:derives G(seen p n t l u a)):derives G(equal t l u a).
Proof.
 eapply(ArithmeticLiftedPassCases.invert G p n t l u a _ tables edge);intros J f more k s en et el eu ea edges.
 pose proof(more _ ok)as cfg;rewrite conditions_rename in cfg;pose proof(more _ ih)as base;rewrite prior_ren in base.
 pose proof(more _ normal)as norm;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in norm.
 assert(ne:derives J(nf(rename_parameters f M)(s 0)(source k s)))by(eapply ArithmeticFactTransport.transport;[|exact norm];repeat first[split|apply eq_reflexivity|apply symmetry;exact en|apply symmetry;exact et|exact tt]).
 pose(fixed:=at_node J(rename_parameters f M)(rr f p)(rn f t)k s cfg base et ne edges).
 apply and_intro;[eapply transitivity;[apply symmetry;exact et|eapply transitivity;[exact(and_left _ _ _ fixed)|exact eu]]|
 eapply transitivity;[apply symmetry;exact el|eapply transitivity;[exact(and_right _ _ _ fixed)|exact ea]]].
Qed.
Lemma at_row G M p t (ok:derives G(conditions M))(tables:derives G(grid p))(ih:derives G(prior M p t)):derives G(row M p t).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose proof(push 4(p 0) G _ ok)as cfg;unfold raise in cfg;rewrite conditions_rename in cfg.
 pose proof(push 4(p 0) G _ tables)as tab;unfold raise,grid in tab;rewrite ArithmeticLiftedPassProgram.model_ren in tab.
 pose proof(push 4(p 0) G _ ih)as base;unfold raise in base;rewrite prior_ren in base.
 eapply(step _ (up_parameters 4 M)(rr(fun i=>4+i)p)(Var 3)(up 4 t)(Var 2)(Var 1)(Var 0));[do 2 apply under;exact cfg|do 2 apply under;exact tab|do 2 apply under;exact base|apply under,here|apply here].
Qed.
Theorem fixed G M p n t l u a (ok:derives G(conditions M))(tables:derives G(grid p))
 (normal:derives G(nf M n t))(edge:derives G(seen p n t l u a)):derives G(equal t l u a).
Proof.
 assert(all:derives G(All(property M p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|apply all_intro,imp_intro].
   eapply(at_row _ (rename_parameters S M)(rr S p)(Var 0)).
   - pose proof(renaming _ _ S ok)as cfg;rewrite conditions_rename in cfg;apply under;exact cfg.
   - pose proof(renaming _ _ S tables)as tab;unfold grid in tab;rewrite ArithmeticLiftedPassProgram.model_ren in tab;apply under;exact tab.
   - unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite property_ren;apply here. }
 pose proof(all_elim G _ t all)as r;rewrite property_inst in r;exact(use _ _ _ _ _ _ _ _ r normal edge).
Qed.
End ArithmeticDevelopedNormalMarkedPass.
Print Assumptions ArithmeticDevelopedNormalMarkedPass.fixed.
