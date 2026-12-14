(** Internal course-of-values induction on the callee domain grade. A
    smaller callee can be queried at its own context, binder, operand,
    body and both receipts in the designated checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticFusedCompactVariableOrigin
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedPaidClassifierAgreement ArithmeticNeutralClassifierReadback ArithmeticTypedSourcePackets
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTypedVariable ArithmeticOffsetContextData ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticFusedSpineProductFormation ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticGroundHornSyntax ArithmeticClauseRenaming ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticPrefixRules ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticSourceSubstitutionReadbackPrice ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticTypedHeadCases ArithmeticFusedSortCalleeLeaves ArithmeticAuxiliaryTypingConstructors ArithmeticDomainSyntax ArithmeticParallelPassObservation ArithmeticSingleModelSelection.
Module ArithmeticFusedSortGradeInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ss:=ArithmeticParallelPassObservation.sub. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation recpt M:=(ArithmeticNeutralClassifierReadback.receipt
 (syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation before:=ArithmeticInductionSyntax.before. Local Abbreviation past:=ArithmeticInductionSyntax.past.

(** The thirteen coordinates are depth, context, operand, annotation,
    body, codomain, subject and classifier endpoints, the domain sort
    code, the codomain sort code and grade, and the observed sort code
    and grade. The induction variable supplies the domain grade. *)
Definition sample M i (s:nat->term):=
 And(cert M(s 0)(s 1)(s 3)(s 4)(s 5)(s 8)i(s 9)(s 10))
 (And(typed M(s 0)(s 1)(s 2)(s 3))(And(sorted M(s 0)(s 1)(s 6)(s 11)(s 12))
 (And(recpt M(s 0)(s 2)(s 4)(s 6))(recpt M(s 0)(s 2)(s 5)(s 7))))).
Definition answer(s:nat->term):=Eq(s 7)(srt(s 11)).
Definition point M i s:=Imp(sample M i s)(answer s).
Definition width M:=Add(syntax_bound M)(normal_bound M).
Definition line M i:=alls 13(width M)(point(up_parameters 13 M)(up 13 i)Var).
Definition property M:=line(rename_parameters S M)(Var 0).
Definition prior M i:=before(property M)i.
Lemma receipt_sub M n u b z f:subst_formula f(recpt M n u b z)=recpt(subst_parameters f M)(st f n)(st f u)(st f b)(st f z).
Proof. unfold recpt,ArithmeticNeutralClassifierReadback.receipt;rewrite ArithmeticGroundHornSyntax.block_subst,
 ArithmeticNeutralClassifierReadback.pair_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma sorted_sub M n D t c j f:subst_formula f(sorted M n D t c j)=sorted(subst_parameters f M)(st f n)(st f D)(st f t)(st f c)(st f j).
Proof. unfold sorted,ArithmeticWorkerBodyLabelledLambda.sorted,ArithmeticWorkerBodyLabelledLambda.number;cbn[subst_formula];
 rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticTypedVariable.unary_subst,fact_subst;reflexivity. Qed.
Lemma typed_sub M n D t T f:subst_formula f(typed M n D t T)=typed(subst_parameters f M)(st f n)(st f D)(st f t)(st f T).
Proof. unfold typed,ArithmeticFusedCompactVariableOrigin.typed;cbn[subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst;reflexivity. Qed.
Lemma cert_sub M n D A t B a i b j f:subst_formula f(cert M n D A t B a i b j)=cert(subst_parameters f M)(st f n)(st f D)(st f A)(st f t)(st f B)(st f a)(st f i)(st f b)(st f j).
Proof. unfold cert,ArithmeticFusedRetainedCalleeFormation.certified,ArithmeticFusedRetainedCalleeFormation.body_fields,ArithmeticRankedLookupInterfaces.grades;
 cbn[subst_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_subst,!sorted_sub,typed_sub,!ArithmeticOffsetContextData.binary_subst;reflexivity. Qed.
Lemma point_sub M i s f:subst_formula f(point M i s)=point(subst_parameters f M)(st f i)(ss f s).
Proof. unfold point,sample,answer;cbn[subst_formula];rewrite cert_sub,typed_sub,sorted_sub,!receipt_sub,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma point_ren M i s f:rename_formula f(point M i s)=point(rename_parameters f M)(rn f i)(rr f s).
Proof. unfold point,sample,answer,cert,ArithmeticFusedRetainedCalleeFormation.certified;cbn[rename_formula];rewrite ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren,ArithmeticFusedCompactVariableOrigin.typed_ren,
 ArithmeticWorkerBodyLabelledLambda.sorted_rename,!ArithmeticNeutralClassifierReadback.receipt_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma sample_ren M i s f:rename_formula f(sample M i s)=sample(rename_parameters f M)(rn f i)(rr f s).
Proof. unfold sample,cert,ArithmeticFusedRetainedCalleeFormation.certified;cbn[rename_formula];
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedRetainedCalleeFormation.body_ren,
 ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticWorkerBodyLabelledLambda.sorted_rename,!ArithmeticNeutralClassifierReadback.receipt_ren;reflexivity. Qed.
Lemma answer_ren s f:rename_formula f(answer s)=answer(rr f s).
Proof. unfold answer,rr;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma point_ext M i s z(e:forall j,j<13->s j=z j):point M i s=point M i z.
Proof. unfold point,sample,answer;repeat rewrite e by lia;reflexivity. Qed.
Lemma line_sub M i f:subst_formula f(line M i)=line(subst_parameters f M)(st f i).
Proof. unfold line;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,ArithmeticGroundHornSyntax.lifted_up;
 f_equal;apply point_ext;intros j hj;unfold ss;apply ArithmeticGroundHornSyntax.lifts_before;exact hj. Qed.
Lemma line_ren M i f:rename_formula f(line M i)=line(rename_parameters f M)(rn f i).
Proof. unfold line;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename;
 f_equal;apply point_ext;intros j hj;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact hj. Qed.
Lemma prop_inst M i:inst i(property M)=line M i.
Proof. unfold inst,property;rewrite line_sub,parameters_inst;reflexivity. Qed.
Lemma prop_ren M f:rename_formula(lift_rename f)(property M)=property(rename_parameters f M).
Proof. unfold property;rewrite line_ren,parameters_shift;reflexivity. Qed.
Lemma prior_ren M i f:rename_formula f(prior M i)=prior(rename_parameters f M)(rn f i).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma past_eq M:past(property M)=prior(rename_parameters S M)(Var 0).
Proof. unfold past,ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;reflexivity. Qed.
Lemma receipt_bounded M n a t F:bounded(recpt M n a t F).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;apply fact_bounded. Qed.
Lemma point_bounded M i s:bounded(point M i s).
Proof. unfold point,sample,answer,cert,ArithmeticFusedRetainedCalleeFormation.certified,ArithmeticFusedRetainedCalleeFormation.body_fields,
 ArithmeticRankedLookupInterfaces.grades,sorted,ArithmeticWorkerBodyLabelledLambda.sorted,typed,ArithmeticFusedCompactVariableOrigin.typed;
 repeat first[apply receipt_bounded|apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|apply fact_bounded|apply bounded_eq|apply bounded_imp|apply bounded_and]. Qed.

Lemma endpoint_bound G M n a t z (p:derives G(recpt M n a t z)):derives G(Le z(normal_bound M)).
Proof. eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact p|];intros J f x h m op rd.
 exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J(rename_parameters f M)(rn f n)x h(rn f z)3 rd). Qed.
Lemma fits G M i s (obs:derives G(sample M i s)):forall j,j<13->derives G(Le(s j)(width M)).
Proof.
 pose(data0:=and_left _ _ _ obs). pose(body:=and_right _ _ _ (and_right _ _ _ data0)).
 pose(grades:=and_left _ _ _ (and_right _ _ _ data0)).
 pose(arg:=and_left _ _ _ (and_right _ _ _ obs)). pose(seen:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ obs))).
 pose(subs:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ obs))).
 pose(aux:=fun j=>ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[s 0;s 1;s 2;s 3]j(and_left _ _ _ arg)).
 pose(b:=fun j=>ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[Succ(s 0);xt(s 1)(s 3);s 4;s 5]j(and_left _ _ _ body)).
 pose(val:=fun c k (d:derives G(fact(syntax_table M)(Succ(syntax_bound M))Natural[c;k])) j=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural[c;k]j d)).
 pose(dom:=val _ _ (and_right _ _ _ (and_left _ _ _ grades))). pose(cod:=val _ _ (and_right _ _ _ (and_right _ _ _ grades))).
 pose(num:=val _ _ (and_right _ _ _ seen)).
 intros j hj;unfold width.
 do 13 (destruct j as [|j];[first[
 solve[eapply transitive;[first[exact(aux 0)|exact(aux 1)|exact(aux 2)|exact(aux 3)|exact(b 2)|exact(b 3)|
 exact(endpoint_bound _ _ _ _ _ _ (and_left _ _ _ subs))|exact(endpoint_bound _ _ _ _ _ _ (and_right _ _ _ subs))]|apply ArithmeticDigitBounds.extend_left]]|
 solve[eapply transitive;[first[exact(dom 0)|exact(cod 0)|exact(cod 1)|exact(num 0)|exact(num 1)]|apply ArithmeticAdditionCancellation.extend_right]]]|]);lia.
Qed.
Definition at_grade G M i s (row:derives G(line M i))(obs:derives G(sample M i s)):derives G(answer s).
Proof. pose proof(ArithmeticUniversalBlocks.assigned 13 G(width M)_ s(fits G M i s obs)row)as h.
 rewrite point_sub,parameters_assign,ArithmeticLocalAssignments.assign_up in h.
 rewrite (point_ext _ _ _ s ltac:(intros j hj;apply ArithmeticLocalAssignments.assign_before;exact hj))in h;exact(imp_elim _ _ _ h obs). Qed.
Theorem lower G M i j s (ih:derives G(prior M i))(strict:derives G(Le(Succ j)i))(obs:derives G(sample M j s)):derives G(answer s).
Proof. pose proof(ArithmeticPrefixRules.use_row G _ i j ih strict)as h;rewrite prop_inst in h;exact(at_grade G M j s h obs). Qed.

Lemma guarded G M i s (mm:derives G(conditions M))(obs:derives G(sample M i s))
 (safe:derives G(ArithmeticFusedSpineProductFormation.allowed(s 2)i)):derives G(answer s).
Proof.
 pose(c:=and_left _ _ _ obs);pose(rest:=and_right _ _ _ obs);pose(a:=and_left _ _ _ rest);pose(seen:=and_left _ _ _ (and_right _ _ _ rest));
 pose(reads:=and_right _ _ _ (and_right _ _ _ rest)).
 exact(ArithmeticFusedPaidClassifierAgreement.compare G M(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6)(s 7)(srt(s 11))(s 8)i(s 9)(s 10)
 mm(and_left _ _ _ c)(and_right _ _ _ c)a safe(and_left _ _ _ reads)(and_right _ _ _ reads)(and_left _ _ _ seen)).
Qed.

Definition high G M:=forall J f i s (product:bool) a b,mv G J f->derives J(prior(rename_parameters f M)i)->
 derives J(sample(rename_parameters f M)i s)->derives J(Le(Succ(Succ Zero))i)->derives J(ArithmeticTypedEnvironmentSyntax.lambda(s 2))->
 derives J(Eq(s 4)(binary(if product then TPi else TApp)a b))->derives J(answer s).

Lemma high_bodies G M (mm:derives G(conditions M))(next:high G M) J f i s (m:mv G J f)
 (ih:derives J(prior(rename_parameters f M)i))(obs:derives J(sample(rename_parameters f M)i s))
 (large:derives J(Le(Succ(Succ Zero))i))(fn:derives J(ArithmeticTypedEnvironmentSyntax.lambda(s 2))):derives J(answer s).
Proof.
 pose(Q:=rename_parameters f M). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions Q)).
 pose(old:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ obs)))).
 eapply(ArithmeticTypedHeadCases.cases J Q(Succ(s 0))(xt(s 1)(s 3))(s 4)(s 5)(answer s)cfg old).
 - intros K g variable a more shape;rewrite answer_ren.
   pose proof(more _ obs)as h;rewrite sample_ren in h.
   pose(q:=rename_parameters g Q). pose(config:=ltac:(lift more cfg conditions_rename):derives K(conditions q)).
   pose(v:=rr g s). pose(rest:=and_right _ _ _ h). pose(operand:=and_left _ _ _ rest). pose(reads:=and_right _ _ _ (and_right _ _ _ rest)).
   pose(ty0:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ rest))). pose(body:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ h)))).
   destruct variable.
   + exact(ArithmeticFusedSortCalleeLeaves.variable K q(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 11)a config operand body ty0
       (and_left _ _ _ reads)(and_right _ _ _ reads)shape).
   + exact(ArithmeticFusedSortCalleeLeaves.sort K q(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 11)a config body ty0
       (and_left _ _ _ reads)(and_right _ _ _ reads)shape).
 - intros K g kind a b more shape;rewrite answer_ren. pose(fg:=fun j=>g(f j)). pose(v:=rr g s).
   pose proof(more _ obs)as h;rewrite sample_ren,ArithmeticCapturedBetaEndpoint.model_comp in h.
   pose proof(more _ ih)as smaller;rewrite prior_ren,ArithmeticCapturedBetaEndpoint.model_comp in smaller.
   pose proof(more _ fn)as fn1;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in fn1.
   pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
   destruct kind.
   + exact(next K fg(rn g i)v true a b both smaller h(more _ large)fn1 shape).
   + apply false_elim;eapply(ArithmeticFusedSortCalleeLeaves.lambda K(rename_parameters fg M)(v 0)(v 1)(v 2)(v 4)(v 6)(v 11)a b);
       [lift both mm conditions_rename|exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h))))|
        exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h))))|exact shape].
   + exact(next K fg(rn g i)v false a b both smaller h(more _ large)fn1 shape).
Qed.
Lemma step G M (mm:derives G(conditions M))(next:high G M) J f i s (m:mv G J f)
 (ih:derives J(prior(rename_parameters f M)i))(obs:derives J(sample(rename_parameters f M)i s)):derives J(answer s).
Proof.
 pose(m1:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters f M))).
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare J i(Succ Zero))| |].
 - eapply guarded;[apply under;exact m1|apply under;exact obs|apply imp_intro,under,here].
 - eapply or_elim;[apply(classical _ (ArithmeticTypedEnvironmentSyntax.lambda(s 2)))| |].
   + exact(high_bodies G M mm next _ f i s (fun V h=>under _ _ _ (under _ _ _ (m V h)))(under _ _ _ (under _ _ _ ih))(under _ _ _ (under _ _ _ obs))
     (under _ _ _ (here _ _))(here _ _)).
   + eapply guarded;[apply under,under;exact m1|apply under,under;exact obs|apply imp_intro,false_elim;eapply imp_elim;[apply under,here|apply here]].
Qed.

Theorem all_rows G M (mm:derives G(conditions M))(next:high G M):derives G(All(property M)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded,point_bounded|].
 apply all_intro,imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 pose(f:=fun j=>13+S j). pose(M0:=rename_parameters S M). pose(M1:=up_parameters 13 M0).
 assert(eqM:M1=rename_parameters f M)by(exact(ArithmeticSingleModelSelection.model_comp (fun j=>13+j) S M)).
 match goal with |-derives ?K _=>assert(m:mv G K f)end.
 { intros V h;apply under;pose proof(ArithmeticBoundedQuantifierBlocks.push 13(width M0)_ _(under _(past(property M))_ (renaming _ _ S h)))as p.
   unfold ArithmeticQuantifierBlocks.raise in p;rewrite ArithmeticDomainSyntax.rename_formula_comp in p;exact p. }
 eapply(step G M mm next _ f (up 13(Var 0))Var m).
 - rewrite <-eqM;apply under;pose proof(ArithmeticBoundedQuantifierBlocks.push 13(width M0)_ _(here(map shift_formula G)(past(property M))))as p.
   unfold ArithmeticQuantifierBlocks.raise in p;rewrite past_eq,prior_ren in p;rewrite past_eq;exact p.
 - rewrite <-eqM;apply here.
Qed.
Theorem run G M i s (mm:derives G(conditions M))(next:high G M)(obs:derives G(sample M i s)):derives G(answer s).
Proof. pose proof(all_elim G _ i(all_rows G M mm next))as row;rewrite prop_inst in row;exact(at_grade G M i s row obs). Qed.
End ArithmeticFusedSortGradeInduction.
Print Assumptions ArithmeticFusedSortGradeInduction.lower.
Print Assumptions ArithmeticFusedSortGradeInduction.all_rows.
Print Assumptions ArithmeticFusedSortGradeInduction.run.
