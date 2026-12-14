(** Replay the right child of an earlier application inside the current
    operator. The structural prefix provides the complete transition at the
    recorded mark while the enclosing beta is still being constructed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSourceLocations
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticInductionSyntax
 ArithmeticUniformStampObservers ArithmeticUniformSweepInduction ArithmeticUniformSweepSite ArithmeticUniformSweep ArithmeticUniformSweepWitness
 ArithmeticUniformSweepActions ArithmeticUniformSweepProvenance ArithmeticScopeViews ArithmeticFactTransport ArithmeticDevelopedBookedChart ArithmeticFusedOccurrenceCopyTreeLive ArithmeticParallelPassObservation ArithmeticDevelopedEnclosingSweptRank ArithmeticDevelopedSweepPredecessor
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticLiftedPassInvariant ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors
 ArithmeticLiftedPassFunctionality ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassProgram ArithmeticDevelopedPhysicalOperandJoint
 ArithmeticHereditaryNormalSetup ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput ArithmeticProjectedNormalSweeps ArithmeticParallelPassBounds
 ArithmeticDevelopedHistoryClock ArithmeticDevelopedOperandClock ArithmeticDevelopedCompactPackage ArithmeticTypedSourcePackets ArithmeticTypedSourceApplicationReadback
 ArithmeticDevelopedClassifierSource ArithmeticDevelopedClassifierRow ArithmeticDevelopedClassifierStageInduction ArithmeticDevelopedPhysicalOperandPredecessor
 ArithmeticDevelopedEnclosingCallerChildren ArithmeticLiftedPassCases ArithmeticProjectedNestedHistories ArithmeticHereditaryNormalSyntax ArithmeticDevelopedProjectedHistory
 ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticTermTowerBounds ArithmeticFusedPathDeclarationSquarePrice EAProofTactics.
Module ArithmeticDevelopedEarlierOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation rr := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends. Local Abbreviation A := ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation pay := ArithmeticUniformSweepWitness.payload. Local Abbreviation output := ArithmeticUniformSweepWitness.output.
Local Abbreviation before := ArithmeticDevelopedSweepPredecessor.prefix. Local Abbreviation motive := ArithmeticUniformSweepInduction.motive.
Local Abbreviation fixed := ArithmeticUniformSweepInduction.fixed. Local Abbreviation family := ArithmeticUniformSweepInduction.pass.
Local Abbreviation site := ArithmeticUniformSweepSite.site. Local Abbreviation app := (ArithmeticCheckerProgram.binary TApp).
Local Abbreviation tag := ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation grid := ArithmeticLiftedPassStorage.fields.
Local Abbreviation valid := ArithmeticLiftedPassAgreementEffects.valid. Local Abbreviation seen := ArithmeticLiftedPassConstructors.seen.
Local Abbreviation pass_at := ArithmeticParallelPassObservation.obs. Local Abbreviation op := ArithmeticRankedRedexProgram.Application.
Local Abbreviation scoped := ArithmeticUniformSweepInduction.scope. Local Abbreviation src := ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value. Local Opaque iterate.

Local Definition compare (p b:nat->term) j := match j with 0=>p 0|1=>p 1|2=>p 2|3=>p 3|4=>p 4|5=>p 5|S(S(S(S(S(S k)))))=>b k end.
Local Lemma valid_up G p J f (m:mv G J f) (old:derives G (valid (grid p))) : derives J (valid (grid (rr f p))).
Proof.
 pose proof (m _ old) as new;rewrite ArithmeticLiftedPassAgreementEffects.valid_ren in new.
 unfold valid,ArithmeticLiftedPassConstructors.tables,rr,grid in new|-*;cbn [ArithmeticLiftedPassStorage.fields] in new|-*.
 rewrite ArithmeticLiftedPassStorage.size_ren,ArithmeticLiftedPassStorage.bound_ren in new;exact new.
Qed.
Local Lemma pin G Q P p b d n t l g h u a mark flag
 (own:derives G (valid (grid p))) (other:derives G (valid b)) (seen0:derives G (seen b n t l u mark))
 (done0:derives G (pay (A Q P) p d n t l g h u a flag)) : derives G (pay (A Q P) p d n t l g h u mark flag).
Proof.
 pose (record := ArithmeticLiftedPassInvariant.trace_out _ _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ (and_right _ _ _ done0))).
 pose (eq := and_right _ _ _ (ArithmeticLiftedPassFunctionality.agree G (compare (grid p) b) n t l u a u mark
                      (and_intro _ _ _ own other) record seen0)).
 pose (F := pay (A Q P) (rr S p) (shift_term d) (shift_term n) (shift_term t) (shift_term l) (shift_term g) (shift_term h)
                 (shift_term u) (Var 0) (shift_term flag)).
 assert (at0 : forall y,inst y F = pay (A Q P) p d n t l g h u y flag).
 { intro y;unfold inst,F;rewrite ArithmeticUniformSweepWitness.payload_sub,!instantiate_shift_term.
   apply ArithmeticUniformSweepWitness.payload_ext;intro k;apply instantiate_shift_term. }
 rewrite <-(at0 mark);eapply eq_subst;[exact eq|rewrite at0;exact done0].
Qed.

Theorem at_grandchild G Q P e old s u (v b:nat->term) goal
 (p:=fixed e)(q:=family e)(d:=e 4)
 (aligned:ArithmeticUniformSweep.aligned e) (outer:site G (A Q P) p q d (op old) s u)
 (prior:derives G (before (A Q P) e (app (s 2) (s 3))))
 (dep:derives G (Eq (v 0) (s 1))) (place:derives G (Eq (app (v 1) (v 2)) (s 2)))
 (lab:derives G (Eq (tag (v 5) (v 3) (v 4)) (s 4))) (physical:derives G (pass_at q (v 0) (v 2) (v 8)))
 (own:derives G (valid (grid p))) (other:derives G (valid b)) (recorded:derives G (seen b (v 0) (v 2) (v 4) (v 8) (v 10)))
 (use:forall J f g h flag,mv G J f -> derives J (scoped (rr f p) (rn f (v 0)) (rn f (v 8))) ->
   derives J (pay (A Q P) (rr f p) (rn f d) (rn f (v 0)) (rn f (v 2)) (rn f (v 4)) g h (rn f (v 8)) (rn f (v 10)) flag) ->
   derives J (rename_formula f goal)) : derives G goal.
Proof.
 assert (smaller:derives G (Le (Succ (v 2)) (app (s 2) (s 3)))).
 { eapply transitive with (s 2);[eapply right_equality;[exact place|apply ArithmeticBinaryConstructors.second_bound]|
   apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]. }
 eapply (ArithmeticDevelopedEnclosingSweptRank.at_reachable G Q P p q d old s u v _ outer dep place lab physical).
 intros J f g h more start scope0 obs0.
 pose proof (more _ prior) as earlier;unfold before in earlier;rewrite ArithmeticInductionSyntax.before_rename,ArithmeticRankedOccurrenceInduction.property_rename in earlier.
 destruct (ArithmeticUniformSweep.align_ren e f aligned) as [width [table0 rest]].
 assert (rk:derives J (ArithmeticRankedRedexCases.entry (rr f e) (Succ (rn f d)) (rn f (v 0)) (rn f (v 2)) (rn f (v 4)) g h)).
 { unfold ArithmeticRankedRedexCases.entry;rewrite width,table0;exact (and_left _ _ _ (and_left _ _ _ start)). }
 pose (permit := ArithmeticRankedOccurrenceInduction.child J (motive (A Q P)) (rr f e) _ _ _ _ _ _ _ earlier (more _ smaller) rk).
 pose (run := ArithmeticUniformSweepInduction.use J (A Q P) (rr f e) _ _ _ _ _ _ _ permit
       (and_intro _ _ _ (eq_reflexivity _ _) (and_intro _ _ _ start (and_intro _ _ _ scope0 obs0)))).
 eapply ArithmeticUniformSweepWitness.open_output;[exact run|];intros H j a flag next result;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (f0 := fun k=>j(f k)). pose (combined := ArithmeticSourceStageSelection.compose _ _ _ _ _ more next).
 pose (newScope := ArithmeticUniformSweepSite.destination J (rr f p) (rr f q) (rn f d) (rn f (v 0)) (rn f (v 2)) (rn f (v 8))
    ltac:(lift more (ArithmeticUniformSweepSite.supplied0 outer) ArithmeticUniformSweepSite.supplied_ren) scope0 obs0).
 pose proof (next _ newScope) as sc;unfold scoped in sc;rewrite ArithmeticCheckerFacts.fact_rename in sc.
 pose proof (combined _ recorded) as copy;rewrite ArithmeticLiftedPassFunctionality.seen_ren in copy.
 erewrite (ArithmeticUniformSweepWitness.payload_ext _ _ (rr f0 p) _ _ _ _ _ _ _ _ _
           (fun k=>rename_term_comp (p k) j f)) in result.
 change (rr f e 4) with (rn f d) in result;rewrite !rename_term_comp in result.
 apply (use H f0 (rn j g) (rn j h) flag combined).
 - unfold scoped,rr in sc|-*;cbn [rn map] in sc;rewrite !rename_term_comp in sc;exact sc.
 - exact (pin H Q P (rr f0 p) (rr f0 b) (rn f0 d) (rn f0 (v 0)) (rn f0 (v 2)) (rn f0 (v 4)) (rn j g) (rn j h)
       (rn f0 (v 8)) a (rn f0 (v 10)) flag (valid_up _ _ _ _ combined own) ltac:(lift combined other ArithmeticLiftedPassAgreementEffects.valid_ren) copy result).
Qed.
Local Abbreviation receipt Q p q d n t l g h :=
 (And (ArithmeticDevelopedBookedChart.booked p q d n t l g h) (ArithmeticFusedOccurrenceCopyTreeLive.good Q p n t l)).
Local Abbreviation lam := (ArithmeticCheckerProgram.binary TLam).

Local Lemma left_receipt G Q P p q d old s r n
 (outer:site G (A Q P) p q d (op old) s (r 9)) (depth:derives G (Eq n (s 1)))
 (edges:derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
 (kids:derives G (ArithmeticUniformSweepProvenance.call (A Q P) p d old s r)) :
 derives G (receipt Q p q d n (lam (r 2) (r 3)) (r 4) (s 6) (r 5)).
Proof.
 pose (before0 := ArithmeticUniformSweepSite.supplied0 outer). pose (permit := ArithmeticUniformSweepSite.enabled outer).
 pose (flag := ArithmeticRankedRedexCases.first_flag (op old) s).
 pose (F := pay (A Q P) (rr S p) (shift_term d) (Var 0) (shift_term (s 2)) (shift_term (s 4)) (shift_term (s 6))
     (shift_term flag) (shift_term (lam (r 2) (r 3))) (shift_term (r 4)) (shift_term (r 5))).
 assert (at0 : forall y, inst y F = pay (A Q P) p d y (s 2) (s 4) (s 6) flag (lam (r 2) (r 3)) (r 4) (r 5)).
 { intro y;unfold inst,F;rewrite ArithmeticUniformSweepWitness.payload_sub,!instantiate_shift_term.
   apply ArithmeticUniformSweepWitness.payload_ext;intro k;apply instantiate_shift_term. }
 pose (sub := ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode (p 1) (p 3) _ _ _
     (and_left _ _ _ (and_left _ _ _ before0)) (ArithmeticUniformSweepSite.source_scoped outer)).
 pose (scope0 := ArithmeticUniformSweepSite.destination G p q d (s 1) (s 2) (lam (r 2) (r 3)) before0
     (and_left _ _ _ sub) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edges)))).
 eapply (ArithmeticDevelopedPhysicalOperandJoint.post_chart G Q P p q d n (s 2) (s 4) (s 6) flag _ _ _
      before0 permit (ArithmeticLiftedPassInvariant.graphs _ _ _ _ permit)).
 - eapply ArithmeticFactTransport.transport;[|exact scope0];repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact depth].
 - rewrite <-at0;eapply eq_subst;[apply symmetry;exact depth|rewrite at0;exact (and_left _ _ _ kids)].
Qed.

(** The earlier argument and the earlier contractum are already booked
    when the current firing is reached. Both marks are the ones in the
    lifted pass, including when the returned lambda was copied. *)
Theorem at_pair G Q P e old s r (v b:nat->term) goal
 (p:=fixed e)(q:=family e)(d:=e 4)(n:=v 0)
 (aligned:ArithmeticUniformSweep.aligned e) (outer:site G (A Q P) p q d (op old) s (r 9))
 (edges:derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
 (kids:derives G (ArithmeticUniformSweepProvenance.call (A Q P) p d old s r))
 (prior:derives G (before (A Q P) e (app (s 2) (s 3))))
 (dep:derives G (Eq n (s 1))) (place:derives G (Eq (app (v 1) (v 2)) (s 2)))
 (lab:derives G (Eq (tag (v 5) (v 3) (v 4)) (s 4))) (physical:derives G (pass_at q n (v 2) (v 8)))
 (own:derives G (valid (grid p))) (other:derives G (valid b)) (recorded:derives G (seen b n (v 2) (v 4) (v 8) (v 10)))
 (use:forall J f g flag,mv G J f ->
   derives J (receipt Q (rr f p) (rr f q) (rn f d) (rn f n) (rn f (v 8)) (rn f (v 10)) g flag) ->
   derives J (receipt Q (rr f p) (rr f q) (rn f d) (rn f n) (lam (rn f (r 2)) (rn f (r 3))) (rn f (r 4)) (rn f (s 6)) (rn f (r 5))) ->
   derives J (rename_formula f goal)) : derives G goal.
Proof.
 pose (left := left_receipt G Q P p q d old s r n outer dep edges kids).
 eapply (at_grandchild G Q P e old s (r 9) v b _ aligned outer prior dep place lab physical own other recorded).
 intros J f g h flag more scope0 completed. apply (use J f g flag more).
 - pose proof (more _ (ArithmeticUniformSweepSite.enabled outer)) as permit;rewrite ArithmeticUniformSweepSite.allowed_ren in permit.
   eapply (ArithmeticDevelopedPhysicalOperandJoint.post_chart J Q P (rr f p) (rr f q) (rn f d) (rn f n) (rn f (v 2)) (rn f (v 4)) g h _ _ _
        ltac:(lift more (ArithmeticUniformSweepSite.supplied0 outer) ArithmeticUniformSweepSite.supplied_ren)
        permit (ArithmeticLiftedPassInvariant.graphs _ _ _ _ permit) scope0 completed).
 - pose proof (more _ left) as result;cbn [rename_formula] in result;
   rewrite ArithmeticDevelopedBookedChart.booked_ren,ArithmeticFusedOccurrenceCopyTreeLive.good_ren,ArithmeticBinaryConstructors.binary_rename in result;exact result.
Qed.
(** Read the literal earlier body with the normalized earlier argument.
    The two histories come from proper subterms of the current application. *)
Theorem at_callee G Q P e old s r (v b:nat->term) tape mid len peak pass M K table h z x W T
 (p:=fixed e)(q:=family e)(d:=e 4)(n:=v 0)(out:=lam (r 2) (r 3))
 (aligned:ArithmeticUniformSweep.aligned e) (outer:site G (A Q P) p q d (op old) s (r 9))
 (edges:derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
 (kids:derives G (ArithmeticUniformSweepProvenance.call (A Q P) p d old s r))
 (prior:derives G (before (A Q P) e (app (s 2) (s 3))))
 (dep:derives G (Eq n (s 1))) (place:derives G (Eq (app (v 1) (v 2)) (s 2)))
 (lab:derives G (Eq (tag (v 5) (v 3) (v 4)) (s 4))) (returned:derives G (Eq (v 12) out))
 (own:derives G (valid (grid p))) (other:derives G (valid b))
 (parts:derives G (ArithmeticLiftedPassCases.observations b ArithmeticLiftedPassProgram.Beta v))
 (ends:derives G (ArithmeticDevelopedEnclosingCallerChildren.endpoints p q v))
 (w:ArithmeticProjectedSweepWindow.paid G tape mid len peak) (time:derives G (Le d len))
 (tables:derives G (ArithmeticParallelPassBounds.ready (dst peak) pass))
 (previous:derives G (ArithmeticDevelopedHistoryClock.line (A Q P) p (ArithmeticParallelPassBounds.runs (dst peak)) (pass 4) d))
 (mk:derives G (conditions K)) (budget:derives G (ArithmeticFusedPathDeclarationSquarePrice.radius peak K))
 (mm:derives G (conditions M)) (fits:derives G (Le (normal_bound M) (src mid)))
 (storage:derives G (ArithmeticCheckerFacts.model (iterate 153 (src mid)) table (Succ (iterate 153 (src mid)))))
 (normal:derives G (ArithmeticHereditaryNormalSyntax.normal M (Succ n) (v 11)))
 (actual:derives G (ArithmeticTypedSourcePackets.read M n (v 8) h z))
 (mt:derives G (ArithmeticCheckerFacts.model W T (Succ W)))
 (copy:derives G (ArithmeticCheckerFacts.fact T (Succ W) ArithmeticCheckerProgram.Substitute [Zero;z;v 11;x])) :
 derives G (ArithmeticDevelopedPhysicalOperandPredecessor.observed K n z (v 11) x).
Proof.
 pose (read_field := fun j=>ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.ReadN [n;v 8;h;z] j actual).
 pose (dep0 := transitive _ _ _ _ (read_field 0) fits).
 pose (body_bound := ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal [Succ n;v 11] 1 normal).
 pose (scope0 := and_right _ _ _ (and_right _ _ _ ends)).
 pose (model := and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 outer))).
 assert (source0:derives G (ArithmeticDevelopedClassifierRow.source K (src mid) table n (v 8) (v 11) out)).
 { eapply (ArithmeticDevelopedClassifierSource.at_inputs G K tape mid len peak table n (v 8) (v 11) out (b 3) (b 2) w mk
     (ArithmeticDevelopedClassifierStageInduction.funded _ _ _ budget) storage dep0 (transitive _ _ _ _ (read_field 1) fits)
     (transitive _ _ _ _ body_bound fits)).
   - exists (p 1),(p 3);exact (model,and_left _ _ _ scope0).
   - exists (p 1),(p 3);exact (model,and_right _ _ _ scope0).
   - exact (and_left _ _ _ (and_right _ _ _ other)).
   - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts)))];
     repeat first [split|exact tt|apply eq_reflexivity|exact returned]. }
 pose (val := ArithmeticDevelopedClassifierRow.value_at _ _ _ _ _ _ _ _ mk storage source0).
 eapply (at_pair G Q P e old s r v b _ aligned outer edges kids prior dep place lab
      (and_left _ _ _ (and_right _ _ _ ends)) own other (and_left _ _ _ (and_right _ _ _ parts))).
 intros J f grade flag more arg closed. rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite iterate_rename in tb.
 pose proof (more _ previous) as past;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in past;unfold dst in past;rewrite iterate_rename in past.
 pose proof (more _ dep0) as dep1;cbn [rename_formula] in dep1;rewrite ArithmeticProjectedNormalSweeps.source_ren in dep1.
 pose (raw1 := ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more val);rewrite ArithmeticProjectedNormalSweeps.source_ren in raw1.
 eapply (ArithmeticDevelopedOperandClock.at_bookings J (rename_parameters f K) (rename_parameters f M) Q P (rr f p) (rr f q) _
      (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f peak) (ArithmeticParallelPassBounds.acted f pass) (rn f d) (rn f n) (rn f (v 8))
      (rn f (v 11)) (rn f out) (rn f (v 10)) grade flag (rn f (r 4)) (rn f (s 6)) (rn f (r 5)) (rn f h) (rn f z) (rn f x) (rn f W) (rn f T)
      arg ltac:(unfold out;rewrite ArithmeticBinaryConstructors.binary_rename;exact closed) (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w) tb (more _ time) dep1 raw1 past);
   first [lift more mk conditions_rename|
     lift more budget ArithmeticFusedPathDeclarationSquarePrice.radius_ren|lift more mm conditions_rename|
     lift more normal ArithmeticHereditaryNormalSyntax.normal_rename|lift more actual ArithmeticTypedSourcePackets.read_rename|
     lift more mt ArithmeticCheckerFacts.model_rename|lift more copy ArithmeticCheckerFacts.fact_rename].
Qed.
End ArithmeticDevelopedEarlierOperand.
Print Assumptions ArithmeticDevelopedEarlierOperand.at_grandchild.
Print Assumptions ArithmeticDevelopedEarlierOperand.at_pair.
Print Assumptions ArithmeticDevelopedEarlierOperand.at_callee.
