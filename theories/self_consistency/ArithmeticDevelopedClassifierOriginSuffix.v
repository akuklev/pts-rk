(** Descent on the registered original right child across a first selected
    beta and its entire recorded suffix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
 ArithmeticFusedOccurrenceCopyQuerySpan ArithmeticLiftedPassBeta ArithmeticDevelopedRegisteredBeta ArithmeticScopeViews ArithmeticUniformSweepEffects ArithmeticFusedOccurrenceCopyDeadline ArithmeticDevelopedFirstPass ArithmeticFusedSelectedQueryPolicy ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedFiringApplication ArithmeticDevelopedBinderAlignment ArithmeticDevelopedRigidReturn ArithmeticTreeCodes ArithmeticDevelopedPrefixedSpineFrame ArithmeticLiftedPassRows ArithmeticOffsetSubstitutionSetup ArithmeticDevelopedClassifierOriginRight ArithmeticDevelopedFirstFiring ArithmeticDevelopedKeptFiring ArithmeticDevelopedPrefixSweep ArithmeticFormulaActions ArithmeticOccurrenceRouteAlternatives ArithmeticDomainDeductions ArithmeticFormulaSubstitution ArithmeticStrongInduction ArithmeticClauseRenaming ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticPairDeductions ArithmeticCallArguments ArithmeticFusedPathClosure ArithmeticDevelopedQueryPath ArithmeticDevelopedObservedNode ArithmeticDevelopedApplicationOrigin ArithmeticRankStampNodes ArithmeticRankStampChildren ArithmeticFusedSelectedTypedMarkRules ArithmeticFusedSelectedQueryCopy ArithmeticFusedSelectedIndexedPosition ArithmeticLiftedPassCases ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticLiftedPassProgram ArithmeticDevelopedFiringDecrease ArithmeticFusedSelectedQueryTable ArithmeticDevelopedClassifierSelectedReturn ArithmeticDevelopedClassifierFiring
 ArithmeticDevelopedPhysicalApplicationOrigin ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedSelectedCallerIdentity ArithmeticDevelopedSignedMarkedPass
 ArithmeticDevelopedEnclosingBodyQuery ArithmeticDevelopedRegisteredDomain ArithmeticDevelopedOperandHeadCases ArithmeticDevelopedRegisteredLeafCallee ArithmeticDevelopedRootOperand ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRootCallee
 ArithmeticDevelopedIssuedSource ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedSourceDecode ArithmeticDevelopedUnchangedDepth ArithmeticDevelopedFiringOrigin
 ArithmeticDevelopedDeclarationGate ArithmeticDevelopedDeclarationPolicy ArithmeticDevelopedSourceChecks
 ArithmeticFusedSelectedApplication ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedIndexedLookup ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedOperandLookup
 ArithmeticFusedSelectedIndexedQuery ArithmeticDevelopedFilteredDeadline ArithmeticFusedOccurrenceCopyCanonicalQuery
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRigid ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedSelectedOrigins
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyUniform ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedSelectedPathStart ArithmeticFusedOccurrenceCopyTree ArithmeticSourceModelWitnesses ArithmeticScopedRenaming
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticRankedCompactRows ArithmeticSelectedStampWitness
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticBinaryConstructors ArithmeticUniformSweepBetaSource
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite ArithmeticUniformSweepInduction ArithmeticUniformSweepChildren
 ArithmeticUniformSweepWitness ArithmeticUniformSweepBeta ArithmeticUniformStampObservers ArithmeticUniformRankedNodes
 ArithmeticUniformSweep ArithmeticInductionSyntax ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedLookupInterfaces ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticAdditionCancellation ArithmeticMaximumFunctionality
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassFunctionality ArithmeticLiftedPassStorage ArithmeticLiftedPassEdges
 ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassConstructors ArithmeticUniformContractumSupply
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticFactTransport ArithmeticCheckerFacts
 ArithmeticCallBounds ArithmeticPrefixRules ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticEquality
 ArithmeticLogicalDeductions EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic.
Module ArithmeticDevelopedClassifierOriginSuffix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation fs:=(nat->term).
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation grant:=ClassifierCopyBranches.grant.
Local Abbreviation Q:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive grant).
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation hit:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation rawbox:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation reg:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation form:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation store:=ArithmeticFusedSelectedQuery.store.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation table:=ArithmeticFusedSelectedIndexedTable.book.
Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds.
Local Abbreviation vertex:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation point:=ArithmeticDevelopedFiringOrigin.point.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].


Local Abbreviation hist:=ArithmeticDevelopedQueryPath.path.
Local Abbreviation seen:=ArithmeticLiftedPassRows.edge.
Local Abbreviation now:=ArithmeticDevelopedObservedNode.now.
Local Abbreviation cells:=ArithmeticFusedSelectedIndexedLookup.cells.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation model:=ArithmeticUniformStampObservers.models.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation valid:=ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation packet:=ArithmeticLiftedPassCases.observations.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation cb b:=(ArithmeticOccurrenceCopyCarrier.fields(b 3)(b 2)(b 5)(b 4)).
Local Abbreviation left0 v:=(app(v 1)(v 2)).
Local Abbreviation mark0 v:=(tag(v 5)(v 3)(v 4)).
Local Abbreviation first_in v:=(vertex(v 0)(left0 v)(mark0 v)).
Local Abbreviation first_out v:=(vertex(v 0)(v 12)(v 13)).
Local Abbreviation child z x o u b:=(cells(z 0)(z 1)(z 2)(z 3)(z 4)(z 5)x(o 12)u b(z 10)(z 11)(z 12)(z 13)(z 14)(z 15)(o 3)(o 13)).
Local Ltac moved m src lem:=let h:=fresh in pose proof(m _ src)as h;rewrite lem in h;exact h.

Lemma pass_path G p n t l u a (from:bounds G p n t l)(to:bounds G p n u a)
 (edge:derives G(seen p n t l u a))(observed:derives G(now p n u a)):
 derives G(hist p(vertex n t l)(vertex n u a)).
Proof.
 pose(v:=fun j=>nth j[n;t;l;Zero;u;a;Zero]Zero).
 eapply(ArithmeticDevelopedQueryPath.one G p v false).
 - intros k hk;destruct from as [[bn bt]bl];destruct to as [[_ bu]ba].
   unfold v;do 7(destruct k as [|k];[first[assumption|apply zero]|]);lia.
 - exact(and_intro _ _ _ edge observed).
Qed.

Lemma selected_pair G p(v:fs)(machine:derives G(valid(grid p)))
 (fire:derives G(packet(grid p)beta v))(selected:derives G(hit(cb(grid p))Zero(v 11))):
 derives G(And(Eq(v 12)(v 8))(Eq(v 13)(v 10))).
Proof.
 eapply(ArithmeticFusedOccurrenceCopyBetaEdge.selected G(cb(grid p))Zero(v 8)(v 10)(v 11)(v 17)(v 12)(v 13)).
 - exact(and_right _ _ _ machine).
 - pose(rest:=and_right _ _ _ (and_right _ _ _ fire));apply and_intro;[exact(and_right _ _ _ rest)|exact(and_left _ _ _ rest)].
 - exact selected.
Qed.

(** Rebuild the indexed origin itself, including its original typed row
    and formation; only the subject, its mark, copy, and rank fields move. *)
Theorem at_child G X Z P w p z fn x o ux br endpoint i j
 (parent:derives G(point X Z P w p endpoint i j z))
 (subject:derives G(Eq(z 6)(app fn x)))
 (registered:derives G(reg X Z P w z x(o 12)ux br(o 0)(o 3)(o 13)))
 (classifier:derives G(Eq(pi(z 10)(z 11))(o 0)))
 (start:bounds G p(z 4)ux br)(route:derives G(hist p(vertex(z 4)ux br)endpoint)):
 derives G(And(Le(Succ x)(z 6))(point X Z P w p endpoint i j(child z x o ux br))).
Proof.
 apply and_intro;[eapply right_equality;[apply symmetry;exact subject|apply ArithmeticBinaryConstructors.second_bound]|].
 pose(prices:=ArithmeticDevelopedClassifierSelectedReturn.point_grades _ _ _ _ _ _ _ _ _ _ parent).
 apply and_intro.
 - apply and_intro.
   + apply ArithmeticCallArguments.call_equal;[reflexivity|intros [|[|[|[|[|[|j0]]]]]] k;first[apply eq_reflexivity|exact(and_left _ _ _ prices)|exact(and_right _ _ _ prices)|cbn in k;lia]].
   + apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ (and_left _ _ _ parent)))].
     pose(rows:=and_right _ _ _ registered).
     apply and_intro;[exact(and_left _ _ _ registered)|apply and_intro].
     * eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rows)];eqs.
     * apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ rows))].
       eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ rows))];eqs.
 - destruct start as [[n t]l];exact(and_intro _ _ _ (and_intro _ _ _ n(and_intro _ _ _ t l))route).
Qed.

Theorem at_fired_child G X Z P w I U D V T oh th p(z v o:fs) fn x uf fl ux br endpoint i j
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V T oh th))
 (law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V))(level:derives G(Eq(v 0)(w 3)))
 (parent:derives G(point X Z P w p endpoint i j z))(subject:derives G(Eq(z 6)(app fn x)))
 (old:derives G(orig X(z 0)(z 1)fn x(pi(z 10)(z 11))o))
 (left:derives G(reg X Z P w z fn(o 10)uf fl(pi(o 0)(o 1))(o 9)(o 11)))
 (right:derives G(reg X Z P w z x(o 12)ux br(o 0)(o 3)(o 13)))
 (lhs:track G p(z 4)uf fl(v 0)(v 1)(v 3))(rhs:track G p(z 4)ux br(v 0)(v 2)(v 4))
 (bank:derives G(model p))(machine:derives G(valid(grid p)))(fire:derives G(packet(grid p)beta v))
 (selected:derives G(hit(cb(grid p))Zero(v 11)))(leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false(v 1))))
 (observed:derives G(now p(v 0)(v 12)(v 13)))(suffix:derives G(hist p(first_out v)endpoint)):
 derives G(And(Le(Succ x)(z 6))(point X Z P w p endpoint i j(child z x o ux br))).
Proof.
 pose(machine0:=and_left _ _ _ (and_right _ _ _ machine)).
 pose(op:=and_left _ _ _ fire).
 pose(id:=ArithmeticDevelopedClassifierOriginRight.identity_at_operator G X Z P w I U D V T oh th z p fn x(pi(z 10)(z 11))o uf fl(v 0)(v 1)(v 3)(v 7)(v 11)(bind(v 14)(v 15)(v 16)(v 17))(cb(grid p))(grid p)
  auth law level old bank left lhs leaf(and_left _ _ _ machine)op machine0 selected).
 pose(joined:=selected_pair _ _ _ machine fire selected).
 pose(et:=and_left _ _ _ joined);pose(el:=and_right _ _ _ joined).
 assert(step:derives G(seen p(v 0)(v 2)(v 4)(v 12)(v 13))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ fire))];eqs. }
 destruct rhs as [[start stop]past].
 pose(through:=pass_path _ _ _ _ _ _ _ stop(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ observed)step observed).
 eapply(at_child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ parent subject right id start).
 eapply ArithmeticFusedPathClosure.compose;[exact(ArithmeticDevelopedOffsetPrefix.forget _ _ _ _ past)|].
 eapply ArithmeticFusedPathClosure.compose;[exact through|exact suffix].
Qed.

Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation exists0:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation ltX:=ArithmeticSelectedStampWitness.lift.
Local Abbreviation ltP:=ArithmeticOffsetSubstitutionSetup.up_parameters.
Local Abbreviation assign:=ArithmeticLocalAssignments.assign.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation st:=subst_term.
Definition at_size X Z P w p e i j t:=exists0 18(width X w)
 (And(Eq(Var 6)(up 18 t))(point(ltX 18 X)(up 18 Z)(ltP 18 P)(rr(fun k=>18+k)w)(rr(fun k=>18+k)p)(up 18 e)(up 18 i)(up 18 j)Var)).

Lemma pack_size G X Z P w p e i j t z (range0:forall k,k<18->derives G(Le(z k)(width X w)))
 (name:derives G(Eq(z 6)t))(node:derives G(point X Z P w p e i j z)):
 derives G(at_size X Z P w p e i j t).
Proof.
 eapply(ArithmeticWitnessAssignments.witnesses G 18(width X w)_ z range0).
 cbn[subst_formula];rewrite ArithmeticDevelopedFiringOrigin.point_sub,ArithmeticSelectedStampWitness.assign_lift,ArithmeticOffsetSubstitutionSetup.parameters_assign,!ArithmeticLocalAssignments.assign_up.
 apply and_intro.
 - change (derives G(Eq(assign 18 z 6)t));rewrite ArithmeticLocalAssignments.assign_before by lia;exact name.
 - erewrite ArithmeticDevelopedFiringOrigin.point_ext;[exact node|intro k;apply ArithmeticLocalAssignments.assign_up|intro k;apply ArithmeticLocalAssignments.assign_up|intros;apply ArithmeticLocalAssignments.assign_before;assumption].
Qed.

Lemma child_bounds G X Z P w z x o ux br (ranges:forall k,k<18->derives G(Le(z k)(width X w)))
 (reg0:derives G(reg X Z P w z x(o 12)ux br(o 0)(o 3)(o 13))):
 forall k,k<18->derives G(Le(child z x o ux br k)(width X w)).
Proof.
 pose(fields:=ArithmeticFusedSelectedIndexedLookup.inputs G X P w(z 0)(z 1)(z 2)(z 3)(z 4)(z 5)x(o 12)ux br (and_right _ _ _ (and_left _ _ _ reg0))).
 pose(typed:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ reg0))).
 pose(ranked:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ reg0)))).
 intros k hk;unfold cells;do 18(destruct k as [|k];[first[apply ranges;lia|solve[field fields]|
 eapply transitive;[exact(ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ 2 typed)|apply ArithmeticFusedSelectedQueryCopy.includes_source]|
 eapply transitive;[first[exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 4 ranked)|exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 5 ranked)]|apply ArithmeticFusedSelectedQueryCopy.includes_source]]|]);lia.
Qed.


Lemma size_ren X Z P w p e i j t f:rename_formula f(at_size X Z P w p e i j t)=
 at_size(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rn f e)(rn f i)(rn f j)(rn f t).
Proof.
 unfold at_size;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticDevelopedFiringOrigin.width_ren;f_equal.
 cbn[rename_formula];rewrite ArithmeticDevelopedFiringOrigin.point_ren,ArithmeticSelectedStampWitness.ren_lift,ArithmeticOffsetSubstitutionSetup.up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;f_equal.
 apply ArithmeticDevelopedFiringOrigin.point_ext;[intro k;apply ArithmeticBoundedClauseSyntax.up_rename|intro k;apply ArithmeticBoundedClauseSyntax.up_rename|intros k b;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact b].
Qed.
Lemma size_sub X Z P w p e i j t f:subst_formula f(at_size X Z P w p e i j t)=
 at_size(sx f X)(st f Z)(sp f P)(sub f w)(sub f p)(st f e)(st f i)(st f j)(st f t).
Proof.
 unfold at_size;rewrite ArithmeticGroundHornSyntax.block_subst;f_equal.
 cbn[subst_formula];rewrite ArithmeticDevelopedFiringOrigin.point_sub,ArithmeticSelectedStampWitness.sub_lift,ArithmeticOffsetSubstitutionSetup.up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;f_equal.
 apply ArithmeticDevelopedFiringOrigin.point_ext;[intro k;apply ArithmeticGroundHornSyntax.lifted_up|intro k;apply ArithmeticGroundHornSyntax.lifted_up|intros k b;unfold sub;cbn[subst_term];apply ArithmeticGroundHornSyntax.lifts_before;exact b].
Qed.
Lemma size_bound X Z P w p e i j t:bounded(at_size X Z P w p e i j t).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;[apply bounded_eq|].
 unfold point,ArithmeticDevelopedFiringOrigin.limits;repeat first[apply ArithmeticFusedSelectedIndexedQuery.matrix_bounded|apply ArithmeticDevelopedQueryPath.path_bounded|apply bounded_le|apply bounded_and].
Qed.

Local Abbreviation before:=ArithmeticInductionSyntax.before.
Local Abbreviation past:=ArithmeticInductionSyntax.past.
Local Abbreviation row X Z P w p e i j:=(at_size(rx S X)(rn S Z)(rp S P)(rr S w)(rr S p)(shift_term e)(shift_term i)(shift_term j)(Var 0)).
Definition minimal X Z P w p e i j t:=And(at_size X Z P w p e i j t)(before(Not(row X Z P w p e i j))t).
Lemma size_ext X Z P w p w1 p1 e i j t(E:forall k,w k=w1 k)(F:forall k,p k=p1 k):
 at_size X Z P w p e i j t=at_size X Z P w1 p1 e i j t.
Proof. unfold at_size;assert(W:width X w=width X w1)by(unfold width;repeat rewrite E;reflexivity);rewrite W;f_equal;f_equal;apply ArithmeticDevelopedFiringOrigin.point_ext;[intro k;unfold rr;rewrite E;reflexivity|intro k;unfold rr;rewrite F;reflexivity|reflexivity]. Qed.
Lemma size_inst X Z P w p e i j t:inst t(row X Z P w p e i j)=at_size X Z P w p e i j t.
Proof.
 unfold inst;rewrite size_sub,ArithmeticSelectedStampWitness.sub_shift,ArithmeticOffsetSubstitutionSetup.parameters_inst,!instantiate_shift_term.
 apply size_ext;intro k;apply instantiate_shift_term.
Qed.
Lemma least G A t (small:bounded A)(present:derives G(inst t A)):
 derives G(Ex(And A(past(Not A)))).
Proof.
 pose(goal:=Ex(And A(past(Not A)))).
 eapply or_elim;[exact(classical G goal)|apply here|apply false_elim].
 pose(K:=Not goal::G).
 assert(none:derives K(All(Not A))).
 { apply ArithmeticStrongInduction.course_of_values;[apply bounded_imp;[exact small|apply bounded_bot]|].
   apply all_intro,imp_intro,imp_intro.
   eapply imp_elim;[do 2 apply under;exact(here _ _)|].
   apply ArithmeticDomainDeductions.fresh_exists,and_intro;[apply here|apply under,here]. }
 eapply imp_elim;[exact(all_elim _ _ t none)|apply under;exact present].
Qed.

Definition smaller X Z P w p e i j t:=BEx t(And(Le(Succ(Var 0))(shift_term t))(row X Z P w p e i j)).
Lemma row_ren X Z P w p e i j f:
 rename_formula(lift_rename f)(row X Z P w p e i j)=row(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rn f e)(rn f i)(rn f j).
Proof.
 rewrite size_ren,ArithmeticSelectedStampWitness.ren_shift,ArithmeticOffsetSubstitutionSetup.parameters_shift,!ArithmeticFormulaActions.rename_shift.
 apply size_ext;intro k;apply ArithmeticFormulaActions.rename_shift.
Qed.
Lemma smaller_ren X Z P w p e i j t f:rename_formula f(smaller X Z P w p e i j t)=
 smaller(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rn f e)(rn f i)(rn f j)(rn f t).
Proof. unfold smaller,BEx;cbn[rename_formula];rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma below G X Z P w p e i j t x (lt0:derives G(Le(Succ x)t))(at0:derives G(at_size X Z P w p e i j x)):
 derives G(smaller X Z P w p e i j t).
Proof.
 apply(ex_intro _ _ x);change(derives G(And(Le x(subst_term(replace_zero x)(shift_term t)))(And(Le(Succ x)(subst_term(replace_zero x)(shift_term t)))(inst x(row X Z P w p e i j))))).
 rewrite instantiate_shift_term,size_inst;apply and_intro;[eapply transitive;[apply successor_right,reflexive|exact lt0]|exact(and_intro _ _ _ lt0 at0)].
Qed.

(** A terminal lambda query retains a strictly smaller registered origin
    when its earlier root beta returned the selected right child. *)
Theorem smaller_at_firing G X Z P w I U D V T oh th p z v fn x endpoint i j
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V T oh th))
 (law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V))(level:derives G(Eq(v 0)(w 3)))
 (origin:derives G(point X Z P w p endpoint i j z))(range0:forall k,k<18->derives G(Le(z k)(width X w)))
 (subject:derives G(Eq(z 6)(app fn x)))(bank:derives G(model p))(machine:derives G(valid(grid p)))
 (at0:bounds G p(v 0)(left0 v)(mark0 v))
 (pre:derives G(prefix p(vertex(z 4)(z 8)(z 9))(first_in v)))
 (fire:derives G(packet(grid p)beta v))(selected:derives G(hit(cb(grid p))Zero(v 11)))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false(v 1))))
 (observed:derives G(now p(v 0)(v 12)(v 13)))(suffix:derives G(hist p(first_out v)endpoint)):
 derives G(smaller X Z P w p endpoint i j(z 6)).
Proof.
 pose(data:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ origin))).
 pose(parent:=ArithmeticDevelopedPhysicalApplicationOrigin.subject_at G X Z P w z(z 6)(app fn x)(z 7)(z 8)(z 9)(pi(z 10)(z 11))(z 16)(z 17) subject data).
 pose(limits:=and_left _ _ _ (and_right _ _ _ origin)).
 assert(start:bounds G p(z 4)(z 8)(z 9))by(repeat split;field limits).
 pose(join:=selected_pair _ _ _ machine fire selected).
 pose(et:=and_left _ _ _ join);pose(el:=and_right _ _ _ join).
 assert(step:derives G(seen p(v 0)(v 2)(v 4)(v 12)(v 13))).
 {eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ fire))];eqs. }
 pose(path0:=pass_path _ _ _ _ _ _ _ (ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ at0)(ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ observed)step observed).
 assert(reach:derives G(hist p(vertex(v 0)(v 2)(v 4))endpoint))by exact(ArithmeticFusedPathClosure.compose _ _ _ _ _ _ path0 suffix).
 eapply(ArithmeticDevelopedPhysicalApplicationOrigin.registered G X Z P w I U D V T oh th z fn x(pi(z 10)(z 11))(z 7)(z 8)(z 9)(z 16)(z 17)p(v 0)(v 1)(v 2)(v 5)(v 3)(v 4)_ auth parent bank start at0 pre).
 intros J f o uf ux bl br more caller left right lhs rhs;rewrite smaller_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in caller.
 pose proof(more _ auth)as auth1;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in auth1.
 pose proof(more _ leaf)as leaf1;unfold Not in leaf1;cbn[rename_formula]in leaf1;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in leaf1.
 pose proof(more _ machine)as mm;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in mm.
 pose(g:=rr f(grid p));pose(box:=rr f(cb(grid p))).
 pose proof(more _ fire)as ff;rewrite ArithmeticLiftedPassFunctionality.observations_ren in ff.
 pose(id:=ArithmeticDevelopedClassifierOriginRight.identity_at_operator J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f I)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f z)(rr f p)(rn f fn)(rn f x)(pi(rn f(z 10))(rn f(z 11)))o uf bl(rn f(v 0))(rn f(v 1))(rn f(v 3))(rn f(v 7))(rn f(v 11))(bind(rn f(v 14))(rn f(v 15))(rn f(v 16))(rn f(v 17))) box g
  auth1 ltac:(moved more law ArithmeticDevelopedDeclarationPolicy.law_ren)(more _ level)caller ltac:(moved more bank ArithmeticUniformStampObservers.models_ren)left lhs leaf1
  (and_left _ _ _ mm)(and_left _ _ _ ff)(and_left _ _ _ (and_right _ _ _ mm))ltac:(moved more selected ArithmeticFusedOccurrenceCopyChoice.picked_ren)).
 destruct rhs as [[from to]trace].
 pose proof(more _ reach)as after;rewrite ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in after.
 pose(route:=ArithmeticFusedPathClosure.compose _ _ _ _ _ _ (ArithmeticDevelopedOffsetPrefix.forget _ _ _ _ trace)after).
 pose proof(more _ subject)as term0;cbn[rename_formula]in term0;rewrite ArithmeticBinaryConstructors.binary_rename in term0.
 pose(next:=at_child J(rx f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rr f z)(rn f fn)(rn f x)o ux br(rn f endpoint)(rn f i)(rn f j)
  ltac:(moved more origin ArithmeticDevelopedFiringOrigin.point_ren)term0 right id from route).
 eapply below;[exact(and_left _ _ _ next)|].
 eapply(pack_size _ _ _ _ _ _ _ _ _ _ (child(rr f z)(rn f x)o ux br));[|apply eq_reflexivity|exact(and_right _ _ _ next)].
 eapply(child_bounds J(rx f X)(rn f Z)(rp f P)(rr f w)(rr f z)(rn f x)o ux br);[|exact right].
 intros k hk;exact(more _ (range0 k hk)).
Qed.

Definition minimum X Z P w p e i j:=Ex(And(row X Z P w p e i j)(past(Not(row X Z P w p e i j)))).
Lemma choose G X Z P w p e i j (found:derives G(ArithmeticDevelopedFiringOrigin.rooted X Z P w p e i j)):
 derives G(minimum X Z P w p e i j).
Proof.
 pose(R:=row X Z P w p e i j).
 assert(existsR:derives G(Ex R)).
 { eapply(ArithmeticBoundedQuantifierBlocks.eliminate 18(width X w));[|exact found];unfold ArithmeticQuantifierBlocks.raise,R.
   match goal with |-derives ?J _=>change (derives J (Ex(rename_formula(lift_rename(fun k=>18+k))(row X Z P w p e i j)))) end;rewrite row_ren.
   apply(ex_intro _ _ (Var 6));rewrite size_inst.
   eapply(pack_size _ _ _ _ _ _ _ _ _ _ Var);[|apply eq_reflexivity|apply here].
   intros k hk;apply under,ArithmeticClauseAssignments.variable_bound;exact hk. }
 pose(goal:=minimum X Z P w p e i j).
 eapply or_elim;[exact(classical G goal)|apply here|apply false_elim].
 pose(K:=Not goal::G).
 assert(none:derives K(All(Not R))).
 { apply ArithmeticStrongInduction.course_of_values;[apply bounded_imp;[apply size_bound|apply bounded_bot]|].
   apply all_intro,imp_intro,imp_intro;eapply imp_elim;[do 2 apply under;apply here|].
   apply ArithmeticDomainDeductions.fresh_exists,and_intro;[apply here|apply under,here]. }
 eapply ex_elim;[apply under;exact existsR|].
 eapply imp_elim;[apply under;exact(ArithmeticDomainDeductions.fresh_all _ _ none)|apply here].
Qed.

Lemma excludes_smaller G X Z P w p e i j t (first:derives G(before(Not(row X Z P w p e i j))t))
 (next:derives G(smaller X Z P w p e i j t)):derives G Bot.
Proof.
 unfold smaller,BEx in next;eapply ex_elim;[exact next|].
 match goal with |-derives (?H::?J) _=>pose(K:=H::J);pose(h:=here J H)end.
 pose proof(renaming G _ S first)as early;rewrite ArithmeticInductionSyntax.before_rename in early.
 pose proof(ArithmeticPrefixRules.use_row K _ (shift_term t)(Var 0)(under _ _ _ early)(and_left _ _ _ (and_right _ _ _ h)))as no.
 rewrite ArithmeticFormulaSubstitution.instantiate_lift_shift in no.
 exact(imp_elim _ _ _ no(and_right _ _ _ (and_right _ _ _ h))).
Qed.

Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation permit:=ArithmeticDevelopedDeclarationGate.permit.
Local Abbreviation appl:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation lab:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation fixed:=ArithmeticUniformSweepInduction.fixed.
Local Abbreviation family:=ArithmeticUniformSweepInduction.pass.
Local Abbreviation ih A e t:=(before(ArithmeticRankedOccurrenceInduction.property(ArithmeticUniformSweepInduction.motive A)e)t).
Local Abbreviation recorded:=ArithmeticDevelopedFirstFiring.recorded.
Local Abbreviation origkey:=(ArithmeticFusedOccurrenceCopyRequests.key(ArithmeticFusedOccurrenceCopyShiftQuery.motive seed)true).

(** Obtain a least registered original term for this very pair of prices,
    from the issued key at the physical firing. *)
Theorem at_launch G X Z P w base I U D V T oh th p q d old s r L C a h i j
 (pol:=permit X Z P w base I U D V T oh th)(A:=clocked Q pol)(eta:=env p)
 (S:ArithmeticUniformSweepSite.site G A p q d(op old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (kids:derives G(ArithmeticUniformSweepProvenance.call A p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d a h))
 (key0:derives G(origkey p(s 1)(appl s)(lab s)i j))(lambda:derives G(shape(r 9))):
 derives G(minimum(sx eta X)(st eta Z)(sp eta P)(ss eta w)p(vertex(s 1)(appl s)(lab s))i j).
Proof.
 pose(perm:=ArithmeticFusedOccurrenceCopyPolicy.permission _ _ _ _ _ _ _ _ _ S).
 pose(purchased:=ArithmeticDevelopedDeclarationGate.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ perm).
 pose(allow:=and_right _ _ _ (ArithmeticDevelopedSourceDecode.depth_at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ purchased))).
 pose(ready:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose(edges:=ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ kids).
 pose(fired:=ArithmeticLiftedPassBeta.install_beta G p q old s d r L C a h ready E F cp post(ArithmeticUniformSweepSite.parent S)(and_left _ _ _ edges)(and_right _ _ _ edges)).
 pose(non:=ArithmeticDevelopedRigidReturn.not_lambda G TApp(ArithmeticTreeCodes.pair_term(s 2)(s 3))(appl s)ltac:(discriminate)(eq_reflexivity _ _)).
 exact(choose _ _ _ _ _ _ _ _ _ (ArithmeticDevelopedFiringOrigin.at_return G X Z P w base I U D V T oh th p q(s 0)(s 1)(appl s)(lab s)(r 9)a(s 10)Zero i j allow ready fired(and_left _ _ _ (ArithmeticUniformSweepSite.parent S))non lambda key0)).
Qed.

Local Lemma valid_up G p J f (m:ArithmeticSourceModelWitnesses.extends G J f)(a:derives G(valid(grid p))):
 derives J(valid(grid(rr f p))).
Proof.
 pose proof(m _ a)as b;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in b.
 unfold valid,ArithmeticLiftedPassConstructors.tables,rr,grid in b|-*;cbn[ArithmeticLiftedPassStorage.fields]in b|-*.
 rewrite ArithmeticLiftedPassStorage.size_ren,ArithmeticLiftedPassStorage.bound_ren in b;exact b.
Qed.
Local Lemma first_up G p v J f (m:ArithmeticSourceModelWitnesses.extends G J f)(a:derives G(packet(grid p)beta v)):
 derives J(packet(grid(rr f p))beta(rr f v)).
Proof.
 pose proof(m _ a)as b;rewrite ArithmeticLiftedPassFunctionality.observations_ren in b.
 unfold packet,ArithmeticLiftedPassConstructors.first,ArithmeticLiftedPassConstructors.second,ArithmeticLiftedPassConstructors.actual_copy,ArithmeticLiftedPassConstructors.beta_op,ArithmeticLiftedPassConstructors.seen,rr,grid in b|-*;cbn[ArithmeticLiftedPassStorage.fields]in b|-*.
 rewrite ArithmeticLiftedPassStorage.size_ren,ArithmeticLiftedPassStorage.bound_ren in b;exact b.
Qed.
Local Lemma select_up G p v J f (m:ArithmeticSourceModelWitnesses.extends G J f)(a:derives G(hit(cb(grid p))Zero(v 11))):
 derives J(hit(cb(grid(rr f p)))Zero(rr f v 11)).
Proof.
 pose proof(m _ a)as b;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren in b.
 assert(eq:forall k,rr f(cb(grid p))k=cb(grid(rr f p))k).
 { intros [|[|[|k]]];[reflexivity|reflexivity|exact(ArithmeticLiftedPassStorage.bound_ren p(p 11)f)|reflexivity]. }
 change (derives J(ArithmeticOccurrenceRouteAlternatives.branch ArithmeticFusedOccurrenceCopyChoice.language true(cb(grid(rr f p)))Zero(rn f(v 11))Zero Zero Zero)).
 rewrite <-(ArithmeticOccurrenceRouteAlternatives.branch_ext ArithmeticFusedOccurrenceCopyChoice.language true _ _ Zero(rn f(v 11))Zero Zero Zero eq);exact b.
Qed.

Local Lemma from_head G X Z P w I U D V T oh th p z v endpoint i j
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V T oh th))
 (law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V))(level:derives G(Eq(v 0)(w 3)))
 (origin:derives G(point X Z P w p endpoint i j z))(range0:forall k,k<18->derives G(Le(z k)(width X w)))
 (subject:derives G(ArithmeticFusedOccurrenceCopyHead.shape false(z 6)))(bank:derives G(model p))(machine:derives G(valid(grid p)))
 (at0:bounds G p(v 0)(left0 v)(mark0 v))(pre:derives G(prefix p(vertex(z 4)(z 8)(z 9))(first_in v)))
 (fire:derives G(packet(grid p)beta v))(selected:derives G(hit(cb(grid p))Zero(v 11)))
 (leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false(v 1))))
 (observed:derives G(now p(v 0)(v 12)(v 13)))(suffix:derives G(hist p(first_out v)endpoint)):
 derives G(smaller X Z P w p endpoint i j(z 6)).
Proof.
 eapply(ArithmeticDevelopedRegisteredLeaf.split_head G false(z 6)_ subject).
 intros J f fn x m eq0;rewrite smaller_ren.
 eapply(smaller_at_firing J(rx f X)(rn f Z)(rp f P)(rr f w)(rn f I)(rn f U)(rn f D)(rn f V)(rn f T)(rn f oh)(rn f th)(rr f p)(rr f z)(rr f v)fn x(rn f endpoint)(rn f i)(rn f j)).
 - moved m auth ArithmeticDevelopedFiringDecrease.facts_ren.
 - moved m law ArithmeticDevelopedDeclarationPolicy.law_ren.
 - exact(m _ level).
 - moved m origin ArithmeticDevelopedFiringOrigin.point_ren.
 - intros k hk;exact(m _ (range0 k hk)).
 - exact eq0.
 - moved m bank ArithmeticUniformStampObservers.models_ren.
 - exact(valid_up _ _ _ _ m machine).
 - pose proof(ArithmeticDevelopedFiringApplication.lift_bounds _ _ _ _ _ _ _ m at0)as b;rewrite ArithmeticBinaryConstructors.binary_rename,?ArithmeticDevelopedPrefixedSpineFrame.tag_ren in b;exact b.
 - pose proof(m _ pre)as b;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticBinaryConstructors.binary_rename,?ArithmeticDevelopedPrefixedSpineFrame.tag_ren in b;exact b.
 - exact(first_up _ _ _ _ _ m fire).
 - exact(select_up _ _ _ _ _ m selected).
 - pose proof(m _ leaf)as b;unfold Not in b;cbn[rename_formula]in b;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in b;exact b.
 - moved m observed ArithmeticDevelopedObservedNode.now_ren.
 - pose proof(m _ suffix)as b;rewrite ArithmeticDevelopedQueryPath.path_ren,ArithmeticFusedOccurrenceCopyTree.key_ren in b;exact b.
Qed.

(** At a least origin the genuine earlier alternative would produce a
    smaller witness for the identical fired query. The coincident first
    edge is answered by the ordinary strict right-child sweep. *)
Theorem read_at_recorded G X Z P w base I U D V T oh th e old s r L C a h z i j v
 (p:=fixed e)(q:=family e)(d:=e 4)
 (pol:=permit X Z P w base I U D V T oh th)(A:=clocked Q pol)(eta:=env p)
 (aligned:ArithmeticUniformSweep.aligned e)(prior:derives G(ih A e(appl s)))
 (S:ArithmeticUniformSweepSite.site G A p q d(op old)s(r 9))
 (E:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (left:derives G(ArithmeticLiftedPassRows.edge p(s 1)(s 2)(s 4)(lam(r 2)(r 3))(r 4)))
 (right:derives G(ArithmeticLiftedPassRows.edge p(s 1)(s 3)(s 5)(r 6)(r 7)))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r L)
 (cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)C a h))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d a h))
 (zero:derives G(hit(ArithmeticFusedOccurrenceCopyBetaEdge.tables p s r d C)Zero(r 3)))
 (origin:derives G(point(sx eta X)(st eta Z)(sp eta P)(ss eta w)p(vertex(s 1)(appl s)(lab s))i j z))
 (ranges:forall k,k<18->derives G(Le(z k)(width(sx eta X)(ss eta w))))
 (least0:derives G(before(Not(row(sx eta X)(st eta Z)(sp eta P)(ss eta w)p(vertex(s 1)(appl s)(lab s))i j))(z 6)))
 (start:bounds G p(v 0)(left0 v)(mark0 v))
 (pre:derives G(prefix p(vertex(z 4)(z 8)(z 9))(first_in v)))
 (fire:derives G(packet(grid p)beta v))(selected:derives G(hit(cb(grid p))Zero(v 11)))
 (source_leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false(v 1))))
 (age:derives G(Le(v 0)(s 1)))
 (tail0:recorded G p(v 0)(left0 v)(mark0 v)(v 12)(v 13)(s 1)(appl s)(lab s)(r 9)a)
 (level:derives G(Eq(s 1)(ss eta w 3)))(neutral:derives G(Not(shape(s 3))))
 (bi:derives G(Le i(rank p)))(bj:derives G(Le j(rank p)))(lambda:derives G(shape(r 9))):
 derives G(read(pars p)(s 1)(r 9)a i j).
Proof.
 destruct tail0 as [[same _]|[observed suffix]].
 - pose(terms:=ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ same)).
   pose(fn:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ terms).
   assert(leaf:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape false(s 2)))).
   {apply imp_intro;eapply imp_elim;[apply under;exact source_leaf|eapply ArithmeticFusedOccurrenceCopyRigid.change;[apply under;apply symmetry;exact fn|apply here]]. }
   exact(ArithmeticDevelopedClassifierOriginRight.at_predecessor G X Z P w base I U D V T oh th e old s r L C a h z i j(v 0)(left0 v)(mark0 v)aligned prior S E left right F cp post zero origin pre same level leaf neutral bi bj lambda).
 - pose(perm:=ArithmeticFusedOccurrenceCopyPolicy.permission _ _ _ _ _ _ _ _ _ S).
   pose(paid:=ArithmeticDevelopedDeclarationGate.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ perm).
   pose(allow:=and_right _ _ _ (ArithmeticDevelopedSourceDecode.depth_at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ paid))).
   pose(data:=ArithmeticDevelopedSourceDecode.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allow).
   pose(auth:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
   pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
   pose(ready:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)).
   pose(fired:=ArithmeticLiftedPassBeta.install_beta G p q old s d r L C a h ready E F cp post(ArithmeticUniformSweepSite.parent S)left right).
   pose(sup:=ArithmeticUniformSweepSite.supplied0 S).
   assert(machine:derives G(valid(grid p)))by(apply and_intro;[field ready|apply and_intro;[exact(ArithmeticDevelopedRegisteredBeta.raw_table G p q ready(and_left _ _ _ (and_right _ _ _ sup)))|field ready]]).
   pose(parent:=and_left _ _ _ (ArithmeticUniformSweepSite.parent S)).
   pose(cols:=ArithmeticRankedCompactRows.field G(pars p)(s 0)(s 1)(appl s)(lab s)(s 10)Zero).
   pose(stop:=pair(pair(cols 1 parent)(cols 2 parent))(cols 3 parent)).
   pose(non:=ArithmeticDevelopedRigidReturn.not_lambda G TApp(ArithmeticTreeCodes.pair_term(s 2)(s 3))(appl s)ltac:(discriminate)(eq_reflexivity _ _)).
   pose(ap:=ArithmeticFusedOccurrenceCopyHead.shape_at G false(appl s)(s 2)(s 3)(eq_reflexivity _ _)).
   pose(subject:=ArithmeticDevelopedFiringApplication.source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ auth origin bank ready fired stop ap non lambda).
   pose(limits:=and_left _ _ _ (and_right _ _ _ origin)).
   assert(src:bounds G p(z 4)(z 8)(z 9))by(repeat split;field limits).
   pose(depth:=and_left _ _ _ (ArithmeticDevelopedUnchangedDepth.along _ _ _ _ _ _ _ _ src start pre)).
   pose(reg0:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ origin))).
   pose(anchor:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ reg0))).
   pose(eq0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ anchor))).
   assert(lo:derives G(Le(ss eta w 3)(z 4)))by(eapply right_equality;[apply symmetry;exact eq0|apply ArithmeticAdditionCancellation.extend_right]).
   pose(root:=ArithmeticMaximumFunctionality.antisymmetric _ _ _ (right_equality _ _ _ _ level age)(transitive _ _ _ _ lo depth)).
   apply false_elim;eapply excludes_smaller;[exact least0|].
   eapply(from_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ auth(and_right _ _ _ paid)root origin ranges subject bank machine start pre fire selected source_leaf observed suffix).
Qed.
(** Fixed numerical prices follow the actual bounded offset/pass history.
    A decorated lambda read is stronger than membership in this span. *)
Local Abbreviation span:=ArithmeticFusedOccurrenceCopyQuerySpan.span.
Lemma along G B p n t l m u a i j
 (source:derives G(span B p n t l i j))
 (route:derives G(hist p(vertex n t l)(vertex m u a))):
 derives G(span B p m u a i j).
Proof.
 apply ArithmeticFusedOccurrenceCopyQuerySpan.introduce;intros J f book mv bd laws.
 pose proof(mv _ route)as path;rewrite ArithmeticDevelopedQueryPath.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in path.
 eapply ArithmeticFusedPathClosure.use_link.
 - exact(and_right _ _ _ (and_right _ _ _ path)).
 - exact bd.
 - rewrite ArithmeticDevelopedQueryPath.condition_at;apply ArithmeticBoundedQuantifierBlocks.introduce.
   exact(and_right _ _ _ (ArithmeticBoundedQuantifierBlocks.fresh 7 _ J _ laws)).
 - eapply ArithmeticFusedOccurrenceCopyQuerySpan.specialize;[exact bd|moved mv source ArithmeticFusedOccurrenceCopyQuerySpan.span_ren|exact laws].
Qed.
Local Lemma app_nonlambda G t (app0:derives G(ArithmeticFusedOccurrenceCopyHead.shape false t)):derives G(Not(shape t)).
Proof.
 eapply(ArithmeticDevelopedRegisteredLeaf.split_head G false t _ app0);intros J f fn x mv eq0.
 unfold Not;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
 exact(ArithmeticDevelopedRigidReturn.not_lambda J TApp(ArithmeticTreeCodes.pair_term fn x)(rn f t)ltac:(discriminate)eq0).
Qed.

(** In particular this applies to [at_fired_child]'s strictly smaller
    right-child origin. Read the child's indexed cell at the two actual
    formation grades, then follow the history to the later application. *)
Theorem prices_at_input G X Z P w p q z n t l i j book
 (addr:derives G(Eq(p 29)book))(size0:derives G(Eq(p 30)(cap X w)))(tab:derives G(table X Z P w book))
 (ready:derives G(ArithmeticLiftedPassStorage.ready p q))(dst:bounds G p n t l)
 (pt:derives G(point X Z P w p(vertex n t l)i j z))(application:derives G(ArithmeticFusedOccurrenceCopyHead.shape false t)):
 derives G(key Q true p n t l i j).
Proof.
 pose(lim:=and_left _ _ _ (and_right _ _ _ pt));pose(path:=and_right _ _ _ (and_right _ _ _ pt)).
 assert(start:bounds G p(z 4)(z 8)(z 9))by(repeat split;field lim).
 pose(copied:=ArithmeticDevelopedApplicationOrigin.reflect _ _ _ _ _ _ _ _ _ ready start dst path application).
 pose(contents:=and_right _ _ _ (and_left _ _ _ pt)).
 pose(issued:=ArithmeticDevelopedClassifierOriginRight.child_cell G X Z P w p z(z 6)(z 7)(z 8)(z 9)(pi(z 10)(z 11))(z 16)(z 17)(z 10)(z 11)(z 12)(z 13)(z 14)(z 15)book addr size0 tab(and_left _ _ _ contents)(eq_reflexivity _ _)(and_right _ _ _ contents)).
 pose(pair0:=ArithmeticDevelopedClassifierSelectedReturn.point_grades _ _ _ _ _ _ _ _ _ _ pt).
 assert(seed0:derives G(key(ArithmeticFusedOccurrenceCopyCanonicalQuery.motive grant)true p(z 4)(z 8)(z 9)(z 13)(z 15))).
 {apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply or_left,or_left,or_left;exact issued|exact(app_nonlambda _ _ copied)]. }
 pose(seed1:=ArithmeticFusedOccurrenceCopyRequests.move_key _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)(symmetry _ _ _ (and_left _ _ _ pair0))(symmetry _ _ _ (and_right _ _ _ pair0))seed0).
 apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[|exact(app_nonlambda _ _ application)].
 apply ArithmeticFusedOccurrenceCopyShiftQuery.enter;eapply along;[|exact path].
 destruct start as [[depth term0]mark];exact(ArithmeticFusedOccurrenceCopyQuerySpan.seed _ _ _ _ _ _ _ _ depth term0 mark seed1).
Qed.

Theorem prices_at_output G X Z P w p q z n t l u a i j book
 (addr:derives G(Eq(p 29)book))(size0:derives G(Eq(p 30)(cap X w)))(tab:derives G(table X Z P w book))
 (ready:derives G(ArithmeticLiftedPassStorage.ready p q))(dst:bounds G p n t l)
 (pt:derives G(point X Z P w p(vertex n t l)i j z))(application:derives G(ArithmeticFusedOccurrenceCopyHead.shape false t))
 (pass:derives G(seen p n t l u a))(observed:derives G(now p n u a)):
 derives G(span grant p n u a i j).
Proof.
 pose(ask:=prices_at_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ addr size0 tab ready dst pt application).
 pose(to:=ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ observed).
 eapply along;[|exact(pass_path _ _ _ _ _ _ _ dst to pass observed)].
 destruct dst as [[depth term0]mark];exact(ArithmeticFusedOccurrenceCopyShiftQuery.extract _ _ _ _ _ _ _ _ depth term0 mark ask).
Qed.
End ArithmeticDevelopedClassifierOriginSuffix.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.selected_pair.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.at_fired_child.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.smaller_at_firing.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.choose.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.excludes_smaller.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.at_launch.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.read_at_recorded.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.along.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.prices_at_input.
Print Assumptions ArithmeticDevelopedClassifierOriginSuffix.prices_at_output.
