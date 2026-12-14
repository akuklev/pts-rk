(** Compare the two lifted physical edges at their actual marked addresses.
    A chronological suffix may contain another pass. A structural predecessor
    of the operator has a different destination from the whole application. *)
From PTSrk.SelfConsistency Require Import EAProofTactics ArithmeticAdditionCancellation ArithmeticDevelopedFiringOrigin StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticFormulaActions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticMaximumFunctionality
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticTreeDeductions ArithmeticFactTransport
 ArithmeticCallCongruence ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticLiftedPassStorage
 ArithmeticLiftedPassRows ArithmeticLiftedPassFunctionality ArithmeticLiftedPassComparisonSyntax ArithmeticLiftedPassAgreementEffects
 ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedApplicationOrigin ArithmeticDevelopedObservedNode
 ArithmeticDevelopedQueryPath ArithmeticSourceModelWitnesses ArithmeticUniformStampObservers ArithmeticLiftedPassInvariant
 ArithmeticStrongInduction ArithmeticInductionSyntax ArithmeticDomainDeductions ArithmeticLiftedPassEdges
 ArithmeticFusedOccurrenceCopyTree ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite
 ArithmeticDevelopedEnclosingCalleeEdge ArithmeticRankedCompactRows ArithmeticUniformRankedNodes
 ArithmeticDevelopedFirstFiring ArithmeticDevelopedFirstPass ArithmeticDevelopedKeptFiring ArithmeticDevelopedUnchangedDepth
 ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedPathInvariant ArithmeticDevelopedLiteralBodyRight ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedFiringPlacement.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation phys:=ArithmeticDevelopedEnclosingCalleeEdge.physical.
Local Abbreviation obs:=ArithmeticDevelopedEnclosingCalleeEdge.obs.
Local Abbreviation src:=ArithmeticDevelopedEnclosingCalleeEdge.before.
Local Abbreviation dst:=ArithmeticDevelopedEnclosingCalleeEdge.after.
Local Abbreviation stamp:=ArithmeticDevelopedEnclosingCalleeEdge.label.
Local Abbreviation appl:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation lab:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields.
Local Abbreviation bet:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation edge:=ArithmeticLiftedPassRows.edge.
Local Abbreviation firstpass:=ArithmeticDevelopedFirstPass.first.
Local Definition compare (p q:nat->term) i:=match i with
 |0=>p 0|1=>p 1|2=>p 2|3=>p 3|4=>p 4|5=>p 5|S(S(S(S(S(S j)))))=>q j end.
Definition placement n t l m u a:=And(Eq n m)(And(Eq t u)(Eq l a)).

Local Lemma change_first G p x y z (eq:derives G(Eq x y))(h:derives G(firstpass p x z)):
 derives G(firstpass p y z).
Proof.
 pose(cast:=eq_subst G x y(firstpass(ArithmeticSuperdevelopmentSubstitutionInduction.ren S p)(Var 0)(shift_term z))eq).
 unfold inst in cast;rewrite !ArithmeticDevelopedFirstPass.first_sub,!instantiate_shift_term in cast.
 match type of cast with derives _ (firstpass ?p0 _ _) -> derives _ (firstpass ?p1 _ _) =>
 rewrite (ArithmeticDevelopedFirstPass.first_ext p0 p _ _ (fun h=>instantiate_shift_term _ _)),
 (ArithmeticDevelopedFirstPass.first_ext p1 p _ _ (fun h=>instantiate_shift_term _ _))in cast end.
 exact(cast h).
Qed.
(** The three fields used by LiteralBodyRight.at_two_firings are obtained
    together on the offset-only arm. The other arm retains a bounded witness
    with both marked endpoints and the rest of the route. *)
Theorem at_recorded_site G (earlier later:phys G) raw mark
 (n:=src earlier 1)(t:=appl(src earlier))(l:=lab(src earlier))
 (v:=dst earlier 9)(b:=stamp earlier)(p:=obs later)
 (m:=src later 1)(u:=appl(src later))(a:=lab(src later))
 (fired:derives G(edge p n t l raw mark))
 (route:ArithmeticDevelopedFirstFiring.recorded G p n t l raw mark m u a(dst later 9)(stamp later))
 (root_bound:derives G(Le m n)):
 derives G(Or(And(Eq(key n t l)(key m u a))(Eq(key n v b)(key m(dst later 9)(stamp later))))
             (Or(placement n v b m u a)(firstpass p(key n v b)(key m u a)))).
Proof.
 pose(c:=compare(grid(obs earlier))(grid p)).
 pose(models:=and_intro _ _ _ (ArithmeticDevelopedEnclosingCalleeEdge.observers _ earlier)
                              (ArithmeticDevelopedEnclosingCalleeEdge.observers _ later)).
 pose(same:=ArithmeticLiftedPassFunctionality.agree G c n t l v b raw mark models
       (ArithmeticDevelopedEnclosingCalleeEdge.recorded _ earlier)fired).
 pose(values:=and_left _ _ _ same);pose(marks:=and_right _ _ _ same).
 pose(keys:=ArithmeticCallCongruence.pair_equal G _ _ _ _ (eq_reflexivity G n)
              (ArithmeticCallCongruence.pair_equal G _ _ _ _ values marks)).
 destruct route as [[input output]|[seen way]].
 - apply or_left,and_intro;[exact input|eapply transitivity;[exact keys|exact output]].
 - apply or_right.
   pose(start:=ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ seen).
   pose(parent:=and_left _ _ _ (ArithmeticUniformSweepSite.parent(ArithmeticDevelopedEnclosingCalleeEdge.site later))).
   pose(cols:=ArithmeticRankedCompactRows.field G(ArithmeticUniformRankedNodes.pars p)(src later 0)m u a(src later 10)Zero).
   pose(stop:=pair(pair(cols 1 parent)(cols 2 parent))(cols 3 parent)).
   pose(split0:=ArithmeticDevelopedFirstPass.split_path G p n raw mark m u a start stop way).
   eapply or_elim;[exact split0|apply or_left|apply or_right].
   + match goal with |-derives ?K _=>pose(J:=K)end.
     assert(off:derives J (ArithmeticDevelopedOffsetPrefix.path p(key n raw mark)(key m u a)))by apply here.
     pose(depth:=ArithmeticDevelopedUnchangedDepth.along J p n raw mark m u a
       ltac:(destruct start as [[h1 h2]h3];repeat split;apply under;assumption)
       ltac:(destruct stop as [[h1 h2]h3];repeat split;apply under;assumption)off).
     pose(eqnm:=ArithmeticMaximumFunctionality.antisymmetric J _ _ (and_left _ _ _ depth)(under _ _ _ root_bound)).
     pose(fields:=imp_elim _ _ _ (and_right _ _ _ depth)(symmetry _ _ _ eqnm)).
     apply and_intro;[exact eqnm|apply and_intro].
     * eapply transitivity;[apply under;exact values|apply symmetry;exact(and_left _ _ _ fields)].
     * eapply transitivity;[apply under;exact marks|apply symmetry;exact(and_right _ _ _ fields)].
   + eapply change_first;[apply under;apply symmetry;exact keys|apply here].
Qed.

(** Supply the root bound from the actual origin's anchor and the bounded
    offset prefix to the earlier input, as in the recorded-origin constructor. *)
Theorem at_registered G X Z K (w:nat->term) z i j (earlier later:phys G) raw mark
 (n:=src earlier 1)(t:=appl(src earlier))(l:=lab(src earlier))
 (v:=dst earlier 9)(b:=stamp earlier)(p:=obs later)
 (m:=src later 1)(u:=appl(src later))(a:=lab(src later))
 (origin:derives G(ArithmeticDevelopedFiringOrigin.point X Z K w p(key m u a)i j z))
 (root:derives G(Eq m(w 3)))
 (start:ArithmeticDevelopedPathInvariant.bounds G p n t l)
 (prefix:derives G(ArithmeticDevelopedOffsetPrefix.path p(key(z 4)(z 8)(z 9))(key n t l)))
 (fired:derives G(edge p n t l raw mark))
 (route:ArithmeticDevelopedFirstFiring.recorded G p n t l raw mark m u a(dst later 9)(stamp later)):
 derives G(Or(And(Eq(key n t l)(key m u a))(Eq(key n v b)(key m(dst later 9)(stamp later))))
             (Or(placement n v b m u a)(firstpass p(key n v b)(key m u a)))).
Proof.
 pose(limits:=and_left _ _ _ (and_right _ _ _ origin)).
 assert(here0:ArithmeticDevelopedPathInvariant.bounds G p(z 4)(z 8)(z 9))by
 (repeat split;EAProofTactics.ProjectField.field limits).
 pose(inc:=and_left _ _ _ (ArithmeticDevelopedUnchangedDepth.along G p _ _ _ _ _ _ here0 start prefix)).
 pose(entry:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ origin))).
 pose(anchor:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ entry))).
 pose(level:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ anchor))).
 assert(from_root:derives G(Le(w 3)(z 4)))by
 (eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact level|apply ArithmeticAdditionCancellation.extend_right]).
 apply(at_recorded_site G earlier later raw mark fired route).
 eapply ArithmeticOrderDeductions.left_equality;[apply symmetry;exact root|eapply ArithmeticOrderDeductions.transitive;[exact from_root|exact inc]].
Qed.

(** Open the strict chronological arm on the earlier physical output. The last
    edge is installed from the actual second site's children and certificate.
    If a pass intervenes, it starts on precisely the earlier marked result and
    must itself produce an application on the way to the second site. *)
Theorem next_at_site G (earlier later:phys G) goal
 (n:=src earlier 1)(v:=dst earlier 9)(b:=stamp earlier)
 (p:=obs later)(q:=ArithmeticDevelopedEnclosingCalleeEdge.family later)
 (m:=src later 1)(u:=appl(src later))(a:=lab(src later))
 (start:derives G(ArithmeticDevelopedObservedNode.now p n v b))
 (way:derives G(ArithmeticDevelopedQueryPath.path p(key n v b)(key m u a)))
 (root_bound:derives G(Le m n))
 (adjacent:forall J f,ArithmeticSourceModelWitnesses.extends G J f->
   derives J(placement (rename_term f n)(rename_term f v)(rename_term f b)
                       (rename_term f m)(rename_term f u)(rename_term f a))->derives J(rename_formula f goal))
 (intervening:forall J f V B,ArithmeticSourceModelWitnesses.extends G J f->
   derives J(edge(ArithmeticSuperdevelopmentSubstitutionInduction.ren f p)
     (rename_term f n)(rename_term f v)(rename_term f b)V B)->
   derives J(ArithmeticDevelopedObservedNode.now(ArithmeticSuperdevelopmentSubstitutionInduction.ren f p)(rename_term f n)V B)->
   derives J(ArithmeticFusedOccurrenceCopyHead.shape false V)->
   derives J(ArithmeticDevelopedQueryPath.path (ArithmeticSuperdevelopmentSubstitutionInduction.ren f p)
     (key(rename_term f n)V B)(key(rename_term f m)(rename_term f u)(rename_term f a)))->
   derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(src0:=ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ start).
 pose(parent:=and_left _ _ _ (ArithmeticUniformSweepSite.parent(ArithmeticDevelopedEnclosingCalleeEdge.site later))).
 pose(cols:=ArithmeticRankedCompactRows.field G(ArithmeticUniformRankedNodes.pars p)(src later 0)m u a(src later 10)Zero).
 pose(dst0:=pair(pair(cols 1 parent)(cols 2 parent))(cols 3 parent)).
 pose(last:=ArithmeticDevelopedEnclosingCalleeEdge.recorded _ later).
 pose(ready:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled(ArithmeticDevelopedEnclosingCalleeEdge.site later))).
 pose(app0:=ArithmeticFusedOccurrenceCopyHead.shape_at G false u(src later 2)(src later 3)(eq_reflexivity _ _)).
 eapply(ArithmeticDevelopedFirstFiring.choose_recorded G p n v b m u a(dst later 9)(stamp later)goal src0 dst0 way last).
 intros J f N T L V B more fit pre step age tail0.
 pose(P:=ArithmeticSuperdevelopmentSubstitutionInduction.ren f p).
 assert(source:ArithmeticDevelopedPathInvariant.bounds J P(rename_term f n)(rename_term f v)(rename_term f b)).
 {destruct src0 as [[h1 h2]h3];repeat split;unfold P;rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(more _ h1)|exact(more _ h2)|exact(more _ h3)]. }
 assert(stop:ArithmeticDevelopedPathInvariant.bounds J P(rename_term f m)(rename_term f u)(rename_term f a)).
 {destruct dst0 as [[h1 h2]h3];repeat split;unfold P;rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(more _ h1)|exact(more _ h2)|exact(more _ h3)]. }
 pose(no_change:=ArithmeticDevelopedUnchangedDepth.along J P _ _ _ _ _ _ source fit pre).
 pose(dn:=ArithmeticMaximumFunctionality.antisymmetric J _ _
     (ArithmeticOrderDeductions.transitive J _ _ _ age(more _ root_bound))(and_left _ _ _ no_change)).
 pose(fixed:=imp_elim _ _ _ (and_right _ _ _ no_change)dn).
 destruct tail0 as [[same _]|[observed suffix]].
 - pose(lev:=ArithmeticPairDeductions.first _ _ _ _ _ same).
   pose(sub:=ArithmeticPairDeductions.second _ _ _ _ _ same).
   apply(adjacent _ f more),and_intro;[eapply transitivity;[apply symmetry;exact dn|exact lev]|apply and_intro].
   + eapply transitivity;[apply symmetry;exact(and_left _ _ _ fixed)|exact(ArithmeticPairDeductions.first _ _ _ _ _ sub)].
   + eapply transitivity;[apply symmetry;exact(and_right _ _ _ fixed)|exact(ArithmeticPairDeductions.second _ _ _ _ _ sub)].
 - pose proof(more _ ready)as table;rewrite ArithmeticLiftedPassStorage.ready_ren in table.
   pose proof(more _ app0)as shape0;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in shape0.
   pose(shape:=ArithmeticDevelopedApplicationOrigin.reflect J P _ N V B _ _ _ table
     (ArithmeticDevelopedKeptFiring.observed_bounds _ _ _ _ _ observed)stop suffix shape0).
   eapply(intervening J f V B more).
   + eapply ArithmeticFactTransport.transport;[|exact step];repeat first[split|apply eq_reflexivity|exact tt|apply symmetry;exact dn|
      exact dn|exact(and_left _ _ _ fixed)|exact(and_right _ _ _ fixed)|apply symmetry;exact(and_left _ _ _ fixed)|apply symmetry;exact(and_right _ _ _ fixed)].
   + pose(cast:=eq_subst J N (rename_term f n)(ArithmeticDevelopedObservedNode.now
       (ArithmeticSuperdevelopmentSubstitutionInduction.ren S P)(Var 0)(shift_term V)(shift_term B))dn).
     unfold inst in cast;rewrite !ArithmeticDevelopedObservedNode.now_sub,!instantiate_shift_term in cast.
     match type of cast with derives _ (ArithmeticDevelopedObservedNode.now ?p0 _ _ _) -> derives _ (ArithmeticDevelopedObservedNode.now ?p1 _ _ _) =>
     rewrite (ArithmeticDevelopedObservedNode.now_ext p0 P _ _ _ (fun h=>instantiate_shift_term _ _)),
     (ArithmeticDevelopedObservedNode.now_ext p1 P _ _ _ (fun h=>instantiate_shift_term _ _)) in cast end.
     exact(cast observed).
   + exact shape.
   + pose(x:=key N V B);pose(y:=key(rename_term f n)V B);pose(z:=key(rename_term f m)(rename_term f u)(rename_term f a)).
     assert(eqxy:derives J(Eq x y))by(apply ArithmeticCallCongruence.pair_equal;[exact dn|apply eq_reflexivity]).
     pose(cast:=eq_subst J x y(ArithmeticDevelopedQueryPath.path(ArithmeticSuperdevelopmentSubstitutionInduction.ren S P)(Var 0)(shift_term z))eqxy).
     unfold inst in cast;rewrite !ArithmeticDevelopedQueryPath.path_sub,!instantiate_shift_term in cast.
     match type of cast with derives _ (ArithmeticDevelopedQueryPath.path ?p0 _ _) -> derives _ (ArithmeticDevelopedQueryPath.path ?p1 _ _) =>
     rewrite (ArithmeticDevelopedQueryPath.path_ext p0 P _ _ (fun h=>instantiate_shift_term _ _)),
     (ArithmeticDevelopedQueryPath.path_ext p1 P _ _ (fun h=>instantiate_shift_term _ _)) in cast end.
     exact(cast suffix).
Qed.

(** At the ordinary predecessor take its bare beta observations, exactly as
    supplied to RegisteredArgumentSite.ordinary. No extra bounded row or
    fully reconstituted earlier site is needed. *)
Theorem at_ordinary G (later:phys G) b v
 (s:=src later)(r:=dst later)(p:=compare b(grid(obs later)))
 (models:derives G(ArithmeticLiftedPassAgreementEffects.valid b))
 (row:derives G(ArithmeticLiftedPassCases.observations b bet v))
 (depth:derives G(Eq(v 0)(s 1)))
 (term_at:derives G(Eq(ArithmeticLiftedPassProgram.source bet v)(s 2)))
 (mark_at:derives G(Eq(ArithmeticLiftedPassProgram.old bet v)(s 4))):
 derives G(And(Eq(v 12)(binary TLam(r 2)(r 3)))
          (And(Eq(v 13)(r 4))(Not(Eq(key(v 0)(v 12)(v 13))(key(s 1)(appl s)(lab s)))))).
Proof.
 assert(both:derives G(ArithmeticLiftedPassAgreementEffects.observers p))by
   exact(and_intro _ _ _ models(ArithmeticDevelopedEnclosingCalleeEdge.observers _ later)).
 pose(cs:=ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticDevelopedEnclosingCalleeEdge.sons later)).
 assert(allrows:derives G(All(ArithmeticLiftedPassComparisonSyntax.property p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticLiftedPassComparisonSyntax.row_bounded|].
   apply all_intro,imp_intro,ArithmeticLiftedPassFunctionality.at_row.
   - pose proof(renaming _ _ S both)as moved;rewrite ArithmeticLiftedPassAgreementEffects.observers_ren in moved;apply under;exact moved.
   - unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite ArithmeticLiftedPassComparisonSyntax.property_ren;apply here. }
 assert(prior:derives G(ArithmeticLiftedPassComparisonSyntax.prior p(s 2))).
 { apply all_intro,imp_intro,imp_intro,under,under;exact(ArithmeticDomainDeductions.fresh_all _ _ allrows). }
 pose(out:=ArithmeticLiftedPassFunctionality.other_row G p(s 1)(s 2)(s 4)(v 12)(v 13)
   (binary TLam(r 2)(r 3))(r 4)bet v both prior(and_left _ _ _ cs)
   depth term_at mark_at(eq_reflexivity _ _)(eq_reflexivity _ _)row).
 apply and_intro;[exact(and_left _ _ _ out)|apply and_intro;[exact(and_right _ _ _ out)|]].
 apply imp_intro.
 match goal with |-derives ?J _=>
 assert(same:derives J(Eq(v 12)(appl s)))by(eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;apply here)
 end.
 eapply ArithmeticTreeDeductions.unary_distinct;[|eapply transitivity;[apply symmetry,under;exact(and_left _ _ _ out)|exact same]];discriminate.
Qed.
End ArithmeticDevelopedFiringPlacement.
Print Assumptions ArithmeticDevelopedFiringPlacement.at_recorded_site.
Print Assumptions ArithmeticDevelopedFiringPlacement.at_registered.
Print Assumptions ArithmeticDevelopedFiringPlacement.next_at_site.
Print Assumptions ArithmeticDevelopedFiringPlacement.at_ordinary.
