(** A single bounded packet contains the four constructed tables and physical
    formation. The numerical universe rule is available at every small
    well-formed telescope in its six-rule table. *)
From ManuscriptArithmeticElaboration Require Export Allocation.
From SourceInduction Require ApplicationRule.
From PTSrk.SelfConsistency Require Import ArithmeticClauseAssignments ArithmeticScopeCarrier ArithmeticUniversalBlocks ArithmeticTermTowerBounds ArithmeticLeastModelSubstitution ArithmeticDigitSubstitution ArithmeticPairEnvelope ArithmeticRelativeHornSyntax.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation sub:=subst_term.
Local Abbreviation W:=Allocation.raw_width.
Local Abbreviation V:=Allocation.six_width.
Definition consequent q K g n D E:=Imp(NumericFormation.telescope (V q) K n D E)
 (NumericFormation.judgment (V q) K n D E g).
Definition universal q K g:=ArithmeticBoundedQuantifierBlocks.alls 3 (W q)
 (consequent (up 3 q)(up 3 K)(up 3 g)(Var 2)(Var 1)(Var 0)).
Lemma six_sub q s:sub s(V q)=V(sub s q).
Proof. unfold Allocation.six_width,NumericFormation.width,Allocation.raw_width;rewrite ArithmeticTermTowerBounds.iterate_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma consequent_sub q K g n D E s:subst_formula s(consequent q K g n D E)=
 consequent(sub s q)(sub s K)(sub s g)(sub s n)(sub s D)(sub s E).
Proof. unfold consequent,NumericFormation.telescope,NumericFormation.judgment;cbn[subst_formula];rewrite !fact_subst;cbn [map sub];rewrite six_sub;reflexivity. Qed.
Lemma universal_sub q K g s:subst_formula s(universal q K g)=universal(sub s q)(sub s K)(sub s g).
Proof. unfold universal;rewrite ArithmeticUniversalBlocks.block_subst,consequent_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold Allocation.raw_width;rewrite ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma all_contexts G q S K g v (six:derives G(TypingProgram.model(V q)S(Succ(W q))K))
 (grade:derives G(fact S(Succ(W q))Natural[g;v])):derives G(universal q K g).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?F::?J) _=>pose(m:=under_block 3 G (W q) F) end.
 pose proof(m _ six)as six';rewrite TypingViews.model_ren,Allocation.six_ren in six'. cbn [rn] in six';unfold W in six';rewrite ArithmeticScopeCarrier.scope_limit_rename in six'.
 moved m grade num;unfold W in num;rewrite ArithmeticScopeCarrier.scope_limit_rename in num.
 eapply NumericFormation.sort_row;[exact six'|apply here|exact num| | | | | |apply reflexive].
 1-3:apply under;first [apply (ArithmeticClauseAssignments.variable_bound 3);lia|
 change (derives _ (Le _ (ArithmeticScopeCarrier.scope_limit (rn (fun i=>3+i) q))));
 rewrite <-ArithmeticScopeCarrier.scope_limit_rename;apply (ArithmeticClauseAssignments.variable_bound 3);lia].
 all:apply ArithmeticDiscreteOrder.reflects;first [exact(field_bound _ _ _ _ _ 0 num)|exact(field_bound _ _ _ _ _ 1 num)].
Qed.
Definition named q c d D t A (x:nat->term):=
 And (Allocation.models q (x 0)(x 1)(x 2)(x 3))
 (And (SourcePacket.formation q (x 0)(x 1)c d D t A (x 4)(x 5))
 (And (fact(x 2)(Succ(W q))Natural[x 4;x 6]) (universal q (x 3)(x 4)))).
Definition packet q c d D t A:=ArithmeticBoundedQuantifierBlocks.exists_block 7 (Allocation.store q)
 (named (up 7 q)(up 7 c)(up 7 d)(up 7 D)(up 7 t)(up 7 A) Var).
Lemma models_sub q R H S K s:subst_formula s(Allocation.models q R H S K)=Allocation.models(sub s q)(sub s R)(sub s H)(sub s S)(sub s K).
Proof. unfold Allocation.models,SubjectTags.model,SubjectTags.table,TypingProgram.model;cbn [subst_formula].
 rewrite !ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst.
 unfold Allocation.raw_width;rewrite ?ArithmeticScopeCarrier.scope_limit_subst,?TagPackets.ceiling_sub,?six_sub.
 cbn[sub];rewrite ?ArithmeticDigitSubstitution.lift_shift,?TagPackets.ceiling_sub,?six_sub,?ArithmeticScopeCarrier.scope_limit_subst;reflexivity.
Qed.
Lemma named_sub q c d D t A x s:subst_formula s(named q c d D t A x)=
 named(sub s q)(sub s c)(sub s d)(sub s D)(sub s t)(sub s A)(fun i=>sub s(x i)).
Proof. unfold named;cbn [subst_formula];rewrite models_sub,Classifier.tag_sub,fact_subst,universal_sub;cbn [sub map];unfold Allocation.raw_width;rewrite ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma packet_ren q c d D t A f:rename_formula f(packet q c d D t A)=packet(rn f q)(rn f c)(rn f d)(rn f D)(rn f t)(rn f A).
Proof. unfold packet;rewrite ArithmeticBoundedClauseSyntax.block_rename,Allocation.store_ren.
 rewrite <-ArithmeticDomainSyntax.variables_substitution,named_sub,!ArithmeticSubstitutionComposition.term_variables,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma seal G q c d D t A x (bounds:forall i,i<7->derives G(Le(x i)(Allocation.store q)))
 (data:derives G(named q c d D t A x)):derives G(packet q c d D t A).
Proof. eapply(ArithmeticWitnessAssignments.witnesses _ 7 _ _ x bounds);rewrite named_sub,!ArithmeticLocalAssignments.assign_up.
 unfold named;exact data. Qed.
Local Ltac carry_bound m H k := pose proof(m _ H)as k;cbn [rename_formula] in k;rewrite Allocation.store_ren in k.
Lemma numerical G q c d D t A R H S K g p
 (tables:derives G(Allocation.models q R H S K))
 (rb:derives G(Le R(Allocation.store q)))(hb:derives G(Le H(Allocation.store q)))
 (sb:derives G(Le S(Allocation.store q)))(kb:derives G(Le K(Allocation.store q)))
 (P:derives G(SourcePacket.formation q R H c d D t A g p)):
 derives G(packet q c d D t A).
Proof.
 pose (original:=and_left _ _ _ tables). pose (h:=and_right _ _ _ (and_right _ _ _ tables)).
 pose (raw:=and_left _ _ _ h). pose (physical:=and_left _ _ _ (and_right _ _ _ P)).
 eapply (Classifier.with_value _ _ _ _ _ (SourceGrade.from_formation _ _ _ _ _ p _ _ _ g original raw (reflexive _ _) physical)).
 intros J f act v grade. rewrite packet_ren.
 pose proof(act _ P)as pr;rewrite SourcePacket.formation_ren in pr.
 pose proof(act _ tables)as mods;rewrite Allocation.models_ren in mods.
 unfold W in grade;rewrite ArithmeticScopeCarrier.scope_limit_rename in grade.
 pose (tree:=and_left _ _ _ (and_right _ _ _ pr)).
 pose (six:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mods))).
 pose (bs:=Allocation.store_bounds J (rn f q)).
 pose (wfit:=transitive _ _ _ _ (ApplicationRule.store_floor J(W(rn f q)))
   (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bs)))).
 pose (rfit:=transitive _ _ _ _ (ApplicationRule.store_floor J(rn f q))(and_left _ _ _ bs)).
 pose (x:=fun i=>nth i [rn f R;rn f H;rn f S;rn f K;rn f g;rn f p;v] Zero).
 apply(seal _ _ _ _ _ _ _ x).
 - carry_bound act rb r0;carry_bound act hb h0;carry_bound act sb s0;carry_bound act kb k0.
   intros [|[|[|[|[|[|[|i]]]]]]] ok;try lia;unfold x;cbn [nth];try assumption.
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 0 grade)|exact wfit].
   + eapply transitive;[exact(OriginalPackets.within _ _ _ _ _ 0 tree)|exact rfit].
   + eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 1 grade)|exact wfit].
 - apply and_intro;[exact mods|apply and_intro;[exact pr|apply and_intro;[exact grade|exact(all_contexts _ _ _ _ _ _ six grade)]]].
Qed.
Theorem build G q u c d D t A (saved:derives G(OriginalPackets.completed u c(tj d D t A)))(fits:derives G(Le u q)):
 derives G(packet q c d D t A).
Proof.
 eapply(Allocation.allocate G q);intros J f R H S K mf tables rb hb sb kb. rewrite packet_ren.
 pose proof(mf _ saved)as old;rewrite OriginalPackets.completed_ren in old.
 eapply(SourcePacket.parse _ _ _ _ _ _ _ _ _ _ _ old (mf _ fits) (and_left _ _ _ tables)
 (and_left _ _ _ (and_right _ _ _ tables))).
 intros L a ma g p formed;rewrite packet_ren.
 pose proof(ma _ tables)as m;rewrite Allocation.models_ren in m.
 carry_bound ma rb r;carry_bound ma hb h;carry_bound ma sb s;carry_bound ma kb k.
 eapply numerical;[exact m|exact r|exact h|exact s|exact k|exact formed].
Qed.
Print Assumptions all_contexts.
Print Assumptions build.
Lemma bounded_tag q h c:bounded(TagPackets.packet q h c).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded. unfold TagPackets.ready_formula,SubjectTags.row.
 apply bounded_and;[apply fact_bounded|apply bounded_and;constructor]. Qed.
Lemma bounded_models q r h s k:bounded(Allocation.models q r h s k).
Proof. unfold Allocation.models.
 apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 apply bounded_and;[unfold SubjectTags.model,SubjectTags.table;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|].
 apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 unfold TypingProgram.model;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded.
Qed.
Lemma bounded_result q c d D t A:bounded(packet q c d D t A).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded. unfold named;apply bounded_and;[apply bounded_models|].
 apply bounded_and;[unfold SourcePacket.formation;apply bounded_and;[apply fact_bounded|apply bounded_and;[apply fact_bounded|apply bounded_and;apply bounded_tag]]|].
 apply bounded_and;[apply fact_bounded|]. apply ArithmeticBoundedQuantifierBlocks.alls_bounded.
 apply bounded_imp;apply fact_bounded.
Qed.
Print Assumptions bounded_result.
