(** Course-of-values induction for typing a captured return. The captured
    row lives in the same finite pair of tables throughout the induction.
    Every quantified coordinate occurs in one of its original facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticFusedCompactVariableOrigin
 ArithmeticCapturedLowerEntry ArithmeticCapturedDependentApplication ArithmeticNeutralClassifierReadback ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticRankStampNodes ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticArgumentPruning
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticClauseRenaming
 ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticParallelPassObservation ArithmeticSingleModelSelection ArithmeticSourceTypedEndpoint
 ArithmeticGuardedCapturedOne ArithmeticGuardedCapturedArgument ArithmeticGuardedArgumentSelection ArithmeticFusedHigherReturnCost ArithmeticTermTowerBounds
 ArithmeticTypedSourceTransfer ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedReturnLeaves ArithmeticTypedHeadCases ArithmeticBinaryConstructors ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedReturnGradeInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ss:=ArithmeticParallelPassObservation.sub. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation up:=ArithmeticClauseFormula.up. Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls.
Local Abbreviation before:=ArithmeticInductionSyntax.before. Local Abbreviation past:=ArithmeticInductionSyntax.past.
Local Abbreviation argfn:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation one:=(Succ Zero).
Local Abbreviation two:=(Succ one). Local Abbreviation cap:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation reserve:=ArithmeticGuardedCapturedOne.reserve.
Local Opaque iterate.

Definition entry M (s:nat->term):=row M s(s 11)(s 12)(s 13)(s 14)(s 15).
Definition answer N (s:nat->term):=ty N(s 0)(s 1)(s 5)(s 6).
Definition point M N i (s:nat->term):=Imp(Eq(s 8)i)(Imp(entry M s)(answer N s)).
Definition width M:=Add(syntax_bound M)(normal_bound M).
Definition line M N i:=alls 16(width M)(point(up_parameters 16 M)(up_parameters 16 N)(up 16 i)Var).
Definition property M N:=line(rename_parameters S M)(rename_parameters S N)(Var 0).
Definition prior M N i:=before(property M N)i.

Lemma entry_ren M s g:rename_formula g(entry M s)=entry(rename_parameters g M)(rr g s).
Proof. apply ArithmeticCapturedLowerEntry.row_ren. Qed.
Lemma answer_ren N s g:rename_formula g(answer N s)=answer(rename_parameters g N)(rr g s).
Proof. apply ArithmeticTypedEnvironmentSyntax.typing_rename. Qed.
Lemma point_ren M N i s f:rename_formula f(point M N i s)=point(rename_parameters f M)(rename_parameters f N)(rn f i)(rr f s).
Proof. unfold point,entry,answer;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Lemma point_sub M N i s f:subst_formula f(point M N i s)=point(subst_parameters f M)(subst_parameters f N)(st f i)(ss f s).
Proof. unfold point,entry,answer;cbn[subst_formula];rewrite ArithmeticCapturedLowerEntry.row_sub,ArithmeticTypedEnvironmentSyntax.typing_subst;reflexivity. Qed.
Lemma point_ext M N i s z (e:forall j,j<16->s j=z j):point M N i s=point M N i z.
Proof. unfold point,entry,answer,row;repeat rewrite e by lia;reflexivity. Qed.
Lemma line_sub M N i f:subst_formula f(line M N i)=line(subst_parameters f M)(subst_parameters f N)(st f i).
Proof. unfold line;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!up_parameters_subst,ArithmeticGroundHornSyntax.lifted_up;
 f_equal;apply point_ext;intros j hj;apply ArithmeticGroundHornSyntax.lifts_before;exact hj. Qed.
Lemma line_ren M N i f:rename_formula f(line M N i)=line(rename_parameters f M)(rename_parameters f N)(rn f i).
Proof. unfold line;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename;
 f_equal;apply point_ext;intros j hj;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact hj. Qed.
Lemma prop_inst M N i:inst i(property M N)=line M N i.
Proof. unfold inst,property;rewrite line_sub,!parameters_inst;reflexivity. Qed.
Lemma prop_ren M N f:rename_formula(lift_rename f)(property M N)=property(rename_parameters f M)(rename_parameters f N).
Proof. unfold property;rewrite line_ren,!parameters_shift;reflexivity. Qed.
Lemma prior_ren M N i f:rename_formula f(prior M N i)=prior(rename_parameters f M)(rename_parameters f N)(rn f i).
Proof. unfold prior;rewrite ArithmeticInductionSyntax.before_rename,prop_ren;reflexivity. Qed.
Lemma past_eq M N:past(property M N)=prior(rename_parameters S M)(rename_parameters S N)(Var 0).
Proof. unfold past,ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite prop_ren;reflexivity. Qed.
Lemma point_bounded M N i s:bounded(point M N i s).
Proof. unfold point,entry,answer,row,ArithmeticFusedCompactVariableOrigin.typed,ArithmeticNeutralClassifierReadback.pair.
 repeat first[apply ArithmeticHereditaryNormalSyntax.normal_bounded|apply ArithmeticTypedEnvironmentSyntax.typing_bounded|
 apply fact_bounded|apply bounded_eq|apply bounded_imp|apply bounded_and]. Qed.

Lemma fits G M s (op:derives G(entry M s)):forall i,i<16->derives G(Le(s i)(width M)).
Proof.
 pose(arg:=and_left _ _ _ (and_left _ _ _ op)).
 pose(body:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ op)))).
 pose(a:=fun i=>ArithmeticRankStampNodes.visible _ _ _ _ _ _ i arg).
 pose(b:=fun i=>ArithmeticRankStampNodes.visible _ _ _ _ _ _ i body).
 assert(su:derives G(ArithmeticTypedSourcePackets.read M(s 0)(s 12)(s 13)(s 5)))by
 (exact(and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ op))))))))))).
 assert(cl:derives G(ArithmeticTypedSourcePackets.read M(s 0)(s 14)(s 15)(s 6)))by
 (exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ op))))))))))).
 pose(sr:=fun i=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i su).
 pose(cr:=fun i=>ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i cl).
 pose(value:=fun c k (r:derives G(fact(syntax_table M)(Succ(syntax_bound M))Natural[c;k])) i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural[c;k]i r)).
 pose(dom:=value(s 7)(s 8)ltac:(field op)). pose(cod:=value(s 9)(s 10)ltac:(field op)).
 intros i hi;unfold width.
 do 16(destruct i as [|i];[first[
 solve[eapply transitive;[first[exact(a 0)|exact(a 1)|exact(a 2)|exact(a 3)|exact(b 2)|exact(b 3)|exact(sr 1)|exact(sr 2)|exact(sr 3)|exact(cr 1)|exact(cr 2)|exact(cr 3)]|apply ArithmeticDigitBounds.extend_left]]|
 solve[eapply transitive;[first[exact(dom 0)|exact(dom 1)|exact(cod 0)|exact(cod 1)]|apply ArithmeticAdditionCancellation.extend_right]]]|]);lia.
Qed.

Lemma at_grade G M N s (all:derives G(line M N(s 8)))(r:derives G(entry M s)):derives G(answer N s).
Proof.
 pose proof(ArithmeticUniversalBlocks.assigned 16 G(width M)_ s(fits _ _ _ r)all)as h.
 rewrite point_sub,!parameters_assign,ArithmeticLocalAssignments.assign_up in h.
 rewrite (point_ext _ _ _ _ s ltac:(intros j hj;apply ArithmeticLocalAssignments.assign_before;exact hj))in h.
 exact(imp_elim _ _ _ (imp_elim _ _ _ h(eq_reflexivity _ _))r).
Qed.
Definition coordinates (s:nat->term)b x h y j i:=match i with 11=>b|12=>x|13=>h|14=>y|15=>j|_=>s i end.
Theorem lower G M N i s b x h y j (ih:derives G(prior M N i))(strict:derives G(Le(Succ(s 8))i))(r:derives G(row M s b x h y j)):
 derives G(ty N(s 0)(s 1)(s 5)(s 6)).
Proof.
 pose proof(ArithmeticPrefixRules.use_row G _ i(s 8)ih strict)as h0;rewrite prop_inst in h0.
 exact(at_grade G M N(coordinates s b x h y j)h0 r).
Qed.

Lemma small G M N v s (mm:derives G(conditions M))(fund:derives G(room N v))(size:derives G(cap M(iterate 3669 v)))
 (space:derives G(reserve N v))(r:derives G(entry M s))(low:derives G(Le(s 8)one)):derives G(answer N s).
Proof.
 exact(and_left _ _ _ (ArithmeticGuardedCapturedOne.result G M N v s(s 11)(s 12)(s 13)(s 14)(s 15)
 mm(and_left _ _ _ fund)(and_left _ _ _ size)(and_right _ _ _ size)space r low)).
Qed.
Lemma neutral G M N v s (mm:derives G(conditions M))(fund:derives G(room N v))(size:derives G(cap M(iterate 3669 v)))
 (r:derives G(entry M s))(head:derives G(Not(argfn(s 2)))):derives G(answer N s).
Proof.
 pose(mn:=and_left _ _ _ fund).
 pose(large:=height_monotone 3669 10000 ltac:(apply PeanoNat.Nat.leb_le;vm_compute;reflexivity) G v).
 assert(incl:derives G(ArithmeticTypedSourceTransfer.includes M N)).
 {apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mm|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mn|]].
  apply and_intro;eapply transitive;[exact(and_left _ _ _ size)|eapply transitive;[exact large|field fund]|exact(and_right _ _ _ size)|eapply transitive;[exact large|field fund]]. }
 pose(fit:=height_monotone (4781+3669) 10000 ltac:(apply PeanoNat.Nat.leb_le;vm_compute;reflexivity) G v).
 eapply and_left;eapply(ArithmeticGuardedCapturedArgument.at_funded G M N s(s 11)(s 12)(s 13)(s 14)(s 15)v mm mn incl(and_left _ _ _ size)(and_right _ _ _ size)).
 - unfold ArithmeticGuardedArgumentSelection.funded;apply and_intro;[|apply and_intro];eapply transitive;[exact fit|field fund|exact fit|field fund|exact fit|field fund].
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;exact head|apply here].
 - exact r.
Qed.

Theorem at_lower_row G M N parent v s t (incl:derives G(ArithmeticTypedSourceTransfer.includes M N))
 (ih:derives G(prior M N parent))(strict:derives G(Le(Succ(s 8))parent))(rows:derives G(ArithmeticCapturedLowerEntry.bounded_rows M v s t)):
 derives G(ArithmeticSourceTypedEndpoint.typed N(s 0)(s 1)(s 5)(s 6)(s 9)).
Proof.
 eapply(ArithmeticCapturedDependentApplication.open_rows G M v s t _ rows);intros J g x h y j m call;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose(s1:=rr g s). pose(M1:=rename_parameters g M). pose(N1:=rename_parameters g N).
 eapply(ArithmeticCapturedDependentApplication.reenter J M1 N1 s1(rn g t)x h y j(rn g(s 9))
 ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename)(eq_reflexivity _ _)call).
 exact(lower J M1 N1(rn g parent)s1(rn g t)x h y j ltac:(lift m ih prior_ren)(m _ strict)call).
Qed.

Definition high G M N:=forall J f i s,mv G J f->derives J(prior(rename_parameters f M)(rename_parameters f N)i)->
 derives J(Eq(s 8)i)->derives J(entry(rename_parameters f M)s)->
 derives J(Imp(argfn(s 2))(Imp(Le two(s 8))(answer(rename_parameters f N)s))).
Lemma step G M N v (mm:derives G(conditions M))(fund:derives G(room N v))(size:derives G(cap M(iterate 3669 v)))
 (space:derives G(reserve N v))(next:high G M N) J f i s (m:mv G J f)
 (prior0:derives J(prior(rename_parameters f M)(rename_parameters f N)i))(eq0:derives J(Eq(s 8)i))(r:derives J(entry(rename_parameters f M)s)):
 derives J(answer(rename_parameters f N)s).
Proof.
 pose(m1:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters f M))).
 pose(f1:=ltac:(lift m fund ArithmeticFusedHigherReturnCost.room_ren):derives J(room(rename_parameters f N)(rn f v))).
 pose(q1:=ltac:(lift m space ArithmeticGuardedCapturedOne.reserve_ren):derives J(reserve(rename_parameters f N)(rn f v))).
 pose proof(m _ size)as sz;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in sz.
 pose(later:=next J f i s m prior0 eq0 r).
 eapply or_elim;[exact(ArithmeticDiscreteOrder.compare J(s 8)one)| |].
 - eapply small;[apply under;exact m1|apply under;exact f1|apply under;exact sz|apply under;exact q1|apply under;exact r|apply here].
 - eapply or_elim;[apply(classical _ (argfn(s 2)))| |].
   + eapply imp_elim;[eapply imp_elim;[apply under,under;exact later|apply here]|apply under,here].
   + eapply neutral;[apply under,under;exact m1|apply under,under;exact f1|apply under,under;exact sz|apply under,under;exact r|apply here].
Qed.

Theorem all_rows G M N v (mm:derives G(conditions M))(fund:derives G(room N v))(size:derives G(cap M(iterate 3669 v)))
 (space:derives G(reserve N v))(next:high G M N):derives G(All(property M N)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded,point_bounded|].
 apply all_intro,imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose(f:=fun j=>16+S j). pose(M0:=rename_parameters S M). pose(M1:=up_parameters 16 M0).
 pose(N0:=rename_parameters S N). pose(N1:=up_parameters 16 N0).
 assert(eqM:M1=rename_parameters f M)by(exact(ArithmeticSingleModelSelection.model_comp (fun j=>16+j) S M)).
 assert(eqN:N1=rename_parameters f N)by(exact(ArithmeticSingleModelSelection.model_comp (fun j=>16+j) S N)).
 match goal with |-derives ?K _=>assert(m:mv G K f)end.
 {intros V h;apply under,under;pose proof(ArithmeticBoundedQuantifierBlocks.push 16(width M0)_ _(under _(past(property M N))_ (renaming _ _ S h)))as p.
  unfold ArithmeticQuantifierBlocks.raise in p;rewrite ArithmeticDomainSyntax.rename_formula_comp in p;exact p. }
 fold N0 N1;rewrite eqN.
 eapply(step G M N v mm fund size space next _ f (up 16(Var 0))Var m).
 - rewrite <-eqM,<-eqN;apply under,under;pose proof(ArithmeticBoundedQuantifierBlocks.push 16(width M0)_ _(here(map shift_formula G)(past(property M N))))as p.
   unfold ArithmeticQuantifierBlocks.raise in p;rewrite past_eq,prior_ren in p;rewrite past_eq;exact p.
 - apply under,here.
 - rewrite <-eqM;apply here.
Qed.
Definition binary_body G M N:=forall J f i s kind a b,mv G J f->derives J(prior(rename_parameters f M)(rename_parameters f N)i)->
 derives J(Eq(s 8)i)->derives J(entry(rename_parameters f M)s)->derives J(Eq(s 11)(binary(ArithmeticBinaryConstructors.tag kind)a b))->
 derives J(Imp(argfn(s 2))(Imp(Le two(s 8))(answer(rename_parameters f N)s))).

Lemma binary_cases G M N v (mm:derives G(conditions M))(fund:derives G(room N v))(size:derives G(cap M(iterate 3669 v)))
 (nodes:binary_body G M N):high G M N.
Proof.
 intros J f i s m ih code prev.
 pose(M1:=rename_parameters f M). pose(N1:=rename_parameters f N).
 pose(m1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose(old:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ prev)))).
 eapply(ArithmeticTypedHeadCases.cases J M1(Succ(s 0))(binary GExtend(s 1)(s 3))(s 11)(s 4)_ m1 old).
 - intros L g isvar a more shape.
   cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,answer_ren;apply imp_intro,imp_intro,under,under.
   pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
   pose proof(more _ prev)as r;rewrite entry_ren,ArithmeticCapturedBetaEndpoint.model_comp in r.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp.
   eapply(ArithmeticFusedReturnLeaves.leaf L(rename_parameters _ M)(rename_parameters _ N)(rn _ v)(rr g s)(rn g(s 11))(rn g(s 12))(rn g(s 13))(rn g(s 14))(rn g(s 15))isvar a);
   [lift both mm conditions_rename|lift both fund ArithmeticFusedHigherReturnCost.room_ren|
   pose proof(both _ size)as z;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in z;exact z|exact r|exact shape].
 - intros L g kind a b more shape;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,answer_ren,ArithmeticCapturedBetaEndpoint.model_comp.
   pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
   pose proof(more _ ih)as small;rewrite prior_ren,!ArithmeticCapturedBetaEndpoint.model_comp in small.
   pose proof(more _ prev)as r;rewrite entry_ren,ArithmeticCapturedBetaEndpoint.model_comp in r.
   exact(nodes L _ (rn g i)(rr g s)kind a b both small(more _ code)r shape).
Qed.
Theorem binary_induction G M N v (mm:derives G(conditions M))(fund:derives G(room N v))(size:derives G(cap M(iterate 3669 v)))
 (space:derives G(reserve N v))(nodes:binary_body G M N):derives G(All(property M N)).
Proof. exact(all_rows G M N v mm fund size space(binary_cases G M N v mm fund size nodes)). Qed.
End ArithmeticFusedReturnGradeInduction.
Print Assumptions ArithmeticFusedReturnGradeInduction.lower.
Print Assumptions ArithmeticFusedReturnGradeInduction.all_rows.
Print Assumptions ArithmeticFusedReturnGradeInduction.at_lower_row.
Print Assumptions ArithmeticFusedReturnGradeInduction.binary_induction.
