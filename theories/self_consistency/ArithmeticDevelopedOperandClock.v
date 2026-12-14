(** The previously swept right child has its own booked output on this chart.
    Its history supplies a ReadN in any funded checker, including when the
    operand reduces to a lambda in a much larger typing observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticSourceLocations
 ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticRelativeModelCarrier ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticConstructedStandardReadbackSyntax ArithmeticNeutralSquarePrice ArithmeticDevelopedCompactPackage ArithmeticDevelopedProjectedPrice
 ArithmeticDevelopedBookedChart ArithmeticDevelopedBookedHistoryClock ArithmeticDevelopedJoinedWindowRead ArithmeticProjectedSweepWindow
 ArithmeticProjectedNormalSweeps ArithmeticProjectedRawInput ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticUniformSweepSite
 ArithmeticUniformSweepWitness ArithmeticUniformSweepProvenance ArithmeticUniformSweepInduction ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticLiftedPassInvariant ArithmeticLiftedPassStorage ArithmeticDevelopedPhysicalOperandJoint
 ArithmeticDevelopedHistoryClock ArithmeticTypedSourceParallelContractum ArithmeticDevelopedReadbackAgreement ArithmeticFactTransport
 ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticDiscreteOrder ArithmeticReadbackWitness
 ArithmeticTypedSourceApplicationReadback ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticDevelopedPhysicalOperandPredecessor
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticDevelopedTerminalRead ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedPrice
 ArithmeticProjectedNestedHistories ArithmeticFusedCalleeReadNormal ArithmeticFusedZeroBinderPrice ArithmeticPolynomialWorkerScope
 ArithmeticSourceTypedEndpoint ArithmeticFusedDomainQuotation ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource ArithmeticLiftedPassEdges
 ArithmeticFusedCalleeReceipt ArithmeticFusedSelectedFiringSource ArithmeticDevelopedTerminalRow ArithmeticExponentLaws ArithmeticRankedRedexCases ArithmeticHereditaryNormalSyntax ArithmeticCallBounds ArithmeticSuccessorDeductions.
Module ArithmeticDevelopedOperandClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters. Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value. Local Abbreviation start := ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source. Local Abbreviation win := ArithmeticProjectedSweepWindow.paid.
Local Abbreviation tables := ArithmeticParallelPassBounds.ready. Local Abbreviation sh := ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation read := ArithmeticTypedSourcePackets.read. Local Abbreviation readable := ArithmeticTypedSourceApplicationReadback.readable.
Local Abbreviation clock := ArithmeticDevelopedHistoryClock.line. Local Abbreviation base := ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation fund := ArithmeticDevelopedCompactPackage.funded. Local Abbreviation run := ArithmeticParallelPassBounds.runs.
Local Abbreviation app := ArithmeticRankedRedexProgram.Application. Local Abbreviation seen := ArithmeticDevelopedReadbackAgreement.agree.
Local Abbreviation pkg := ArithmeticConstructedStandardReadbackSyntax.package. Local Abbreviation pay := ArithmeticNeutralSquarePrice.paid.
Local Abbreviation sx := ArithmeticConstructedStandardReadbackSyntax.syntax_bound. Local Abbreviation nx := ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Opaque iterate.

Lemma install_read G K v n x y price goal (mk : derives G (conditions K)) (budget : derives G (fund v K))
 (package : derives G (pkg price n x y)) (cost : derives G (pay price (iterate 850 v)))
 (use : forall J g h, mv G J g -> derives J (read (rm g K) (rn g n) (rn g x) h (rn g y)) -> derives J (rename_formula g goal)) : derives G goal.
Proof.
 pose (ss := transitive _ _ _ _ (and_left _ _ _ cost) (and_left _ _ _ budget)).
 pose (nn := transitive _ _ _ _ (and_right _ _ _ cost) (and_right _ _ _ budget)).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact package];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |- derives (?A::?L) _ => pose (g:=fun j=>3+j);pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G (ArithmeticConstructedStandardReadbackSyntax.storage price) A);pose (data:=here L A) end.
 pose (K1 := rm g K). pose (mk1 := ltac:(lift m mk conditions_rename) : derives _ (conditions K1)).
 pose proof (m _ ss) as sy;cbn [rename_formula] in sy;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename in sy.
 pose proof (m _ nn) as nr;cbn [rename_formula] in nr;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in nr.
 apply (use _ g (Var 0) m).
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ (nx (rn g price)) (normal_bound K1) (sx (rn g price)) (syntax_bound K1)
        (Var 2) (syntax_table K1) (Var 1) (normal_table K1) ArithmeticNormalizedProgram.ReadN _);
   first [exact nr|exact sy|exact (original_model _ _ mk1)|exact (normal_model _ _ mk1)|field data].
Qed.

Lemma booked_read G K R P p q e mid len v pass n x d l g flag
 (w : win G e mid len v) (tb : derives G (tables (dst v) pass)) (time : derives G (Le d len))
 (scope : ArithmeticProjectedRawInput.scoped G n x) (fits : derives G (Le (Add n x) (start mid)))
 (book : derives G (ArithmeticDevelopedBookedChart.booked p q d n x l g flag))
 (tree : derives G (ArithmeticFusedOccurrenceCopyTreeLive.good R p n x l))
 (previous : derives G (clock (base R P) p (run (dst v)) (pass 4) d))
 (mk : derives G (conditions K)) (budget : derives G (fund v K)) : derives G (ArithmeticFusedSelectedFiringSource.normalizes K n x).
Proof.
 eapply (ArithmeticDevelopedBookedHistoryClock.at_deadline G R P p q e mid len v pass n x d l g flag _ w tb time scope fits book tree previous).
 intros J f N y H more mn normal trace.
 pose (K1 := rm f K).
 pose (k1 := ltac:(lift more mk conditions_rename) : derives J (conditions K1)).
 pose proof (more _ fits) as begin0;cbn [rename_formula rename_term] in begin0;unfold start in begin0;rewrite iterate_rename in begin0.
 pose proof (more _ tb) as tb1;rewrite ArithmeticParallelPassBounds.ready_rename in tb1;unfold dst in tb1;rewrite iterate_rename in tb1.
 pose (package := ArithmeticDevelopedJoinedWindowRead.package_scoped J _ (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f v)
       (ArithmeticParallelPassBounds.acted f pass) N (rn f n) (rn f x) y (rn f d) H
       (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w) tb1 begin0 (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more scope) trace mn normal).
 rewrite ArithmeticFusedSelectedFiringSource.normalizes_ren.
 eapply (install_read J K1 (rn f v) (rn f n) (rn f x) y _ _ k1 ltac:(lift more budget ArithmeticDevelopedCompactPackage.funded_ren)
               package (ArithmeticDevelopedProjectedPrice.fee _ _ _ _ _ _ _ _ trace)).
 intros L a script later reduced;rewrite ArithmeticFusedSelectedFiringSource.normalizes_ren.
 eapply ArithmeticFusedSelectedFiringSource.pack;exact reduced.
Qed.

Lemma at_booking G K M R P p q e mid len v pass n x z h d l g flag
 (w : win G e mid len v) (tb : derives G (tables (dst v) pass)) (time : derives G (Le d len))
 (scope : ArithmeticProjectedRawInput.scoped G n x) (fits : derives G (Le (Add n x) (start mid)))
 (book : derives G (ArithmeticDevelopedBookedChart.booked p q d n x l g flag))
 (tree : derives G (ArithmeticFusedOccurrenceCopyTreeLive.good R p n x l))
 (previous : derives G (clock (base R P) p (run (dst v)) (pass 4) d))
 (mk : derives G (conditions K)) (budget : derives G (fund v K)) (mm : derives G (conditions M))
 (actual : derives G (read M n x h z)) : derives G (readable K n x z).
Proof.
 pose (got := booked_read G K R P p q e mid len v pass n x d l g flag w tb time scope fits book tree previous mk budget).
 eapply (ArithmeticFusedSelectedFiringSource.use _ _ _ _ _ got).
 intros J f script y more reduced;rewrite ArithmeticTypedSourceApplicationReadback.readable_rename.
 pose (same := seen J (rm f K) (rm f M) true _ _ script _ _ _
    ltac:(lift more mk conditions_rename) ltac:(lift more mm conditions_rename) reduced ltac:(lift more actual ArithmeticTypedSourcePackets.read_rename)).
 eapply ArithmeticReadbackWitness.introduce;eapply ArithmeticFactTransport.transport;[|exact reduced];
    repeat first [split|exact tt|apply eq_reflexivity|exact same].
Qed.

Local Abbreviation registered R p q d n x mark grade flag :=
 (And (ArithmeticDevelopedBookedChart.booked p q d n x mark grade flag) (ArithmeticFusedOccurrenceCopyTreeLive.good R p n x mark)).
Local Lemma registered_ren R p q d n x mark grade flag f : rename_formula f (registered R p q d n x mark grade flag) =
 registered R (ArithmeticParallelPassObservation.ren f p) (ArithmeticParallelPassObservation.ren f q) (rn f d) (rn f n) (rn f x)
      (rn f mark) (rn f grade) (rn f flag).
Proof. cbn [rename_formula];rewrite ArithmeticDevelopedBookedChart.booked_ren,ArithmeticFusedOccurrenceCopyTreeLive.good_ren;reflexivity. Qed.
Local Lemma right_booking G R P p q d old s r (n := s 1) (a := r 6)
 (site : ArithmeticUniformSweepSite.site G (base R P) p q d (app old) s (r 9))
 (edges : derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
 (kids : derives G (ArithmeticUniformSweepProvenance.call (base R P) p d old s r)) :
 derives G (registered R p q d n a (r 7) (s 7) (r 8)).
Proof.
 pose (cash := ArithmeticUniformSweepSite.supplied0 site). pose (access := ArithmeticUniformSweepSite.enabled site).
 pose (models := and_left _ _ _ cash).
 pose (sc := ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode (p 1) (p 3) n (s 2) (s 3)
           (and_left _ _ _ models) (ArithmeticUniformSweepSite.source_scoped site)).
 pose (out := ArithmeticUniformSweepSite.destination G p q d n (s 3) a cash (and_right _ _ _ sc)
           (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edges))))).
 exact (ArithmeticDevelopedPhysicalOperandJoint.post_chart G R P p q d n (s 3) (s 5) (s 7) (s 8)
            a (r 7) (r 8) cash access (ArithmeticLiftedPassInvariant.graphs _ _ _ _ access) out (and_right _ _ _ kids)).
Qed.

Lemma operand_at G K M R P p q e mid len v pass d n a t out h z mark grade flag
 (book : derives G (registered R p q d n a mark grade flag))
 (w : win G e mid len v) (tb : derives G (tables (dst v) pass)) (time : derives G (Le d len))
 (depth : derives G (Le n (src mid))) (raw : ArithmeticProjectedRawInput.value G (src mid) n Zero a t out)
 (previous : derives G (clock (base R P) p (run (dst v)) (pass 4) d)) (mk : derives G (conditions K)) (budget : derives G (fund v K))
 (mm : derives G (conditions M)) (actual : derives G (read M n a h z)) : derives G (readable K n a z).
Proof.
 pose (chart := and_left _ _ _ book). pose (stamp := and_right _ _ _ (and_right _ _ _ chart)).
 pose (models := and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ chart)))).
 assert (scope : ArithmeticProjectedRawInput.scoped G n a) by (exists (p 1),(p 3);exact (and_left _ _ _ models,and_left _ _ _ stamp)).
 pose (op := ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ raw).
 pose (bound := ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute [Zero;a;t;out] 1 op)).
 assert (fits : derives G (Le (Add n a) (start mid))).
 { eapply transitive;[apply (sum_bound G n a (iterate 153 (src mid)));[eapply transitive;[exact depth|apply increasing]|exact bound]|].
   unfold start,src;rewrite <-!iterate_add;apply height_monotone;lia. }
 exact (at_booking G K M R P p q e mid len v pass n a z h d mark grade flag w tb time scope fits
        (and_left _ _ _ book) (and_right _ _ _ book) previous mk budget mm actual).
Qed.
Theorem right_child G K M R P p q e mid len v pass d old s r h z
 (n := s 1) (a := r 6)
 (site : ArithmeticUniformSweepSite.site G (base R P) p q d (app old) s (r 9))
 (edges : derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
 (kids : derives G (ArithmeticUniformSweepProvenance.call (base R P) p d old s r))
 (w : win G e mid len v) (tb : derives G (tables (dst v) pass)) (time : derives G (Le d len))
 (depth : derives G (Le n (src mid))) (raw : ArithmeticProjectedRawInput.value G (src mid) n Zero a (r 3) (r 9))
 (previous : derives G (clock (base R P) p (run (dst v)) (pass 4) d)) (mk : derives G (conditions K)) (budget : derives G (fund v K))
 (mm : derives G (conditions M)) (actual : derives G (read M n a h z)) : derives G (readable K n a z).
Proof.
 exact (operand_at G K M R P p q e mid len v pass d n a (r 3) (r 9) h z (r 7) (s 7) (r 8)
      (right_booking G R P p q d old s r site edges kids) w tb time depth raw previous mk budget mm actual).
Qed.
Local Abbreviation observed := ArithmeticDevelopedPhysicalOperandPredecessor.observed.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation small := ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation room := ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation rr := ArithmeticParallelPassObservation.ren.
Local Abbreviation raw := ArithmeticProjectedRawInput.value.

Local Lemma quote_budget G I M v n t
 (mi : derives G (conditions I)) (mm : derives G (conditions M))
 (budget : derives G (fund v I)) (cost : derives G (small I (iterate 1106 v)))
 (depth : derives G (Le (Succ n) (dst v))) (size : derives G (Le t (dst v)))
 (body : derives G (nf M (Succ n) t)) :
 (derives G (nf I (Succ n) t) *
  derives G (small I (iterate 1150 v)) *
  derives G (Le (normal_bound I) (iterate 2352 v)) *
  derives G (Le (ArithmeticPolynomialWorkerScope.capacity (dst v)) (syntax_bound I)) *
  derives G (Le (ArithmeticFusedDomainQuotation.capacity (dst v)) (normal_bound I)))%type.
Proof.
 assert (reserve : forall k, k+48<=850 ->
   derives G (And (Le (iterate k (dst v)) (syntax_bound I)) (Le (iterate k (dst v)) (normal_bound I)))).
 { intros k fits;unfold dst;rewrite <-iterate_add;apply and_intro;eapply transitive;[apply (height_monotone _ 850 fits)|exact (and_left _ _ _ budget)|
      apply (height_monotone _ 850 fits)|exact (and_right _ _ _ budget)]. }
 pose (cap := reserve 128 ltac:(lia)).
 pose (normal := ArithmeticFusedCalleeReadNormal.recover G M I (dst v) (Succ n) t mm mi (and_left _ _ _ cap) (and_right _ _ _ cap) depth size body).
 assert (bs : derives G (Le (ArithmeticPolynomialWorkerScope.capacity (dst v)) (syntax_bound I))).
 { eapply transitive;[eapply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticPolynomialWorkerScope.capacity_subst ArithmeticSourceTypedEndpoint.scope_height);apply reflexive|
      exact (and_left _ _ _ (reserve 83 ltac:(lia)))]. }
 assert (bn : derives G (Le (ArithmeticFusedDomainQuotation.capacity (dst v)) (normal_bound I))).
 { eapply transitive;[eapply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticSourceTypedEndpoint.quote_sub ArithmeticSourceTypedEndpoint.quote_height);apply reflexive|
      exact (and_right _ _ _ (reserve 107 ltac:(lia)))]. }
 assert (fit : derives G (small I (iterate 1150 v))).
 { apply and_intro;eapply transitive;[exact (and_left _ _ _ cost)|apply height_monotone;lia|exact (and_right _ _ _ cost)|apply height_monotone;lia]. }
 assert (limit : derives G (Le (normal_bound I) (iterate 2352 v))) by (eapply transitive;[exact (and_right _ _ _ cost)|apply height_monotone;lia]).
 exact (normal,fit,limit,bs,bn).
Qed.
Lemma price_at G I M K v n a z h t out c y W T
 (mi : derives G (conditions I)) (mm : derives G (conditions M)) (mk : derives G (conditions K))
 (budget : derives G (fund v I)) (cost : derives G (small I (iterate 1106 v))) (cash : derives G (room v K))
 (depth : derives G (Le (Succ n) (dst v))) (size : derives G (Le t (dst v))) (body : derives G (nf M (Succ n) t))
 (arg : derives G (read I n a h z)) (contractum : derives G (read I n out c y))
 (model0 : derives G (model W T (Succ W))) (op : derives G (fact T (Succ W) Substitute [Zero;a;t;out])) :
 derives G (ArithmeticFusedCalleeReceipt.priced K (iterate 3054 v) n z t y).
Proof.
 destruct (quote_budget G I M v n t mi mm budget cost depth size body) as [[[[normal fit]limit]bs]bn].
 exact (ArithmeticDevelopedPhysicalOperandJoint.forward G I I K v (dst v) n a z h t out c y W T
   mi mi mk cash fit limit bs bn depth size normal arg contractum model0 op).
Qed.

Local Lemma interchange G I K M v n a z t out x W T
 (mi : derives G (conditions I)) (mk : derives G (conditions K)) (mm : derives G (conditions M))
 (budget : derives G (fund v I)) (cost : derives G (small I (iterate 1106 v))) (cash : derives G (room v K))
 (depth : derives G (Le (Succ n) (dst v))) (size : derives G (Le t (dst v)))
 (body : derives G (nf M (Succ n) t)) (operand : derives G (readable I n a z))
 (physical : derives G (observed I n a t out)) (mt : derives G (model W T (Succ W)))
 (copy : derives G (fact T (Succ W) Substitute [Zero;z;t;x])) : derives G (observed K n z t x).
Proof.
 destruct (quote_budget G I M v n t mi mm budget cost depth size body) as [[[[normal fit]limit]bs]bn].
 eapply ex_elim;[exact operand|].
 match goal with |- derives (?A::?C) _ => pose (m:=ArithmeticSourceModelWitnesses.under_binder G A);pose (rd:=and_right _ _ _ (here C A)) end.
 unfold shift_formula;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 eapply (ArithmeticDevelopedPhysicalOperandJoint.at_residual _ (rm S I) (rm S I) (rm S K) (rn S v) (rn S (dst v))
     (rn S n) (rn S a) (rn S z) (Var 0) (rn S t) (rn S out) (rn S x) (rn S W) (rn S T));
   try first [exact rd|lift m mi conditions_rename|lift m mk conditions_rename|lift m cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren|
     lift m normal ArithmeticHereditaryNormalSyntax.normal_rename|lift m physical ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren|
     lift m mt model_rename|lift m copy fact_rename|exact (m _ depth)|exact (m _ size)].
 - pose proof (m _ fit) as f;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in f;exact f.
 - pose proof (m _ limit) as f;cbn [rename_formula] in f;rewrite iterate_rename in f;exact f.
 - pose proof (m _ bs) as f;cbn [rename_formula] in f;rewrite ArithmeticPolynomialWorkerScope.capacity_rename in f;exact f.
 - pose proof (m _ bn) as f;cbn [rename_formula] in f;rewrite ArithmeticFusedDomainQuotation.capacity_rename in f;exact f.
Qed.

(** Both receipts come from the same predecessor at the copied beta. Allocate
    the temporary checker inside EA. Its size depends only on the paid window. *)
Theorem at_bookings G K M R P p q e mid len v pass d n a t out child_mark child_grade child_flag mark grade flag h z x W T
 (child : derives G (registered R p q d n a child_mark child_grade child_flag))
 (closed : derives G (registered R p q d n out mark grade flag))
 (w : win G e mid len v) (tb : derives G (tables (dst v) pass)) (time : derives G (Le d len))
 (depth : derives G (Le n (src mid))) (physical : raw G (src mid) n Zero a t out)
 (previous : derives G (clock (base R P) p (run (dst v)) (pass 4) d))
 (mk : derives G (conditions K)) (cash : derives G (room v K)) (mm : derives G (conditions M))
 (normal : derives G (nf M (Succ n) t)) (actual : derives G (read M n a h z))
 (mt : derives G (model W T (Succ W))) (copy : derives G (fact T (Succ W) Substitute [Zero;z;t;x])) :
 derives G (observed K n z t x).
Proof.
 pose (over := ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w).
 assert (bound : derives G (Le (iterate 153 (src mid)) (dst v))).
 { eapply transitive;[|exact over];unfold src,start;rewrite <-iterate_add;apply height_monotone;lia. }
 pose (nt := transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute [Zero;a;t;out] 2
           (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ physical))) bound).
 assert (nn : derives G (Le (Succ n) (dst v))).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact depth|].
   eapply transitive;[apply ArithmeticExponentLaws.lower|].
   eapply transitive;[apply (height_monotone 1 153);lia|exact bound]. }
 eapply (ArithmeticDevelopedCompactPackage.allocate G v);intros J f I more mi cost budget.
 rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 pose (w1 := ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose proof (more _ tb) as tb1;rewrite ArithmeticParallelPassBounds.ready_rename in tb1;unfold dst in tb1;rewrite iterate_rename in tb1.
 pose (raw1 := ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more physical);rewrite ArithmeticProjectedNormalSweeps.source_ren in raw1.
 pose proof (more _ depth) as dep;cbn [rename_formula] in dep;rewrite ArithmeticProjectedNormalSweeps.source_ren in dep.
 pose proof (more _ previous) as prev;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in prev;unfold dst in prev;rewrite iterate_rename in prev.
 pose (mm1 := ltac:(lift more mm conditions_rename) : derives J (conditions (rm f M))).
 pose (rd := operand_at J I (rm f M) R P (rr f p) (rr f q) _ (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f v)
     (ArithmeticParallelPassBounds.acted f pass) (rn f d) (rn f n) (rn f a) (rn f t) (rn f out) (rn f h) (rn f z)
     (rn f child_mark) (rn f child_grade) (rn f child_flag) ltac:(lift more child registered_ren) w1 tb1 (more _ time)
     dep raw1 prev mi budget mm1 ltac:(lift more actual ArithmeticTypedSourcePackets.read_rename)).
 pose proof (more _ closed) as booking;cbn [rename_formula] in booking;rewrite ArithmeticDevelopedBookedChart.booked_ren,ArithmeticFusedOccurrenceCopyTreeLive.good_ren in booking.
 pose (term := ArithmeticDevelopedTerminalRead.from_chart J I R P (rr f p) (rr f q) _ (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f v)
    (ArithmeticParallelPassBounds.acted f pass) (rn f n) (rn f out) (rn f d) (rn f mark) (rn f grade) (rn f flag)
    w1 tb1 (more _ time) (ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ raw1)
    (ArithmeticDevelopedProjectedHistory.raw_bound _ _ _ _ _ _ _ dep raw1) (and_left _ _ _ booking) (and_right _ _ _ booking) prev mi budget).
 pose (spent := ArithmeticDevelopedTerminalRead.read J I _ (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f v)
     (ArithmeticParallelPassBounds.acted f pass) (rn f n) (rn f a) (rn f t) (rn f out) (rn f d) w1 tb1 dep raw1 mi budget term).
 pose proof (more _ nn) as nn1;pose proof (more _ nt) as nt1;cbn [rename_formula rename_term] in nn1,nt1;unfold dst in nn1,nt1;rewrite iterate_rename in nn1,nt1.
 exact (interchange J I (rm f K) (rm f M) (rn f v) (rn f n) (rn f a) (rn f z) (rn f t) (rn f out) (rn f x) (rn f W) (rn f T)
   mi ltac:(lift more mk conditions_rename) mm1 budget cost ltac:(lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
   nn1 nt1 ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename) rd spent ltac:(lift more mt model_rename) ltac:(lift more copy fact_rename)).
Qed.

Theorem body G K M R P p q e mid len v pass d old s r mark flag h z x W T
 (n := s 1) (a := r 6) (t := r 3) (out := r 9)
 (site : ArithmeticUniformSweepSite.site G (base R P) p q d (app old) s out)
 (edges : derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
 (kids : derives G (ArithmeticUniformSweepProvenance.call (base R P) p d old s r))
 (post : derives G (ArithmeticUniformSweepBeta.post p s r d mark flag))
 (edge : derives G (ArithmeticUniformSweepWitness.transition (base R P) p n (ArithmeticUniformSweepBetaSource.app s)
    (ArithmeticUniformSweepBetaSource.label s) (s 10) Zero out mark flag))
 (w : win G e mid len v) (tb : derives G (tables (dst v) pass)) (time : derives G (Le d len))
 (depth : derives G (Le n (src mid))) (physical : raw G (src mid) n Zero a t out)
 (previous : derives G (clock (base R P) p (run (dst v)) (pass 4) d))
 (mk : derives G (conditions K)) (cash : derives G (room v K)) (mm : derives G (conditions M))
 (normal : derives G (nf M (Succ n) t)) (actual : derives G (read M n a h z))
 (mt : derives G (model W T (Succ W))) (copy : derives G (fact T (Succ W) Substitute [Zero;z;t;x])) :
 derives G (observed K n z t x).
Proof.
 pose (paid := ArithmeticUniformSweepSite.supplied0 site). pose (ok := ArithmeticUniformSweepSite.enabled site).
 pose (sc := ArithmeticUniformSweepSite.destination G p q d _ _ _ paid (ArithmeticUniformSweepSite.source_scoped site) (ArithmeticUniformSweepSite.real site)).
 pose (closed := ArithmeticDevelopedPhysicalOperandJoint.post_chart G R P p q d n (ArithmeticUniformSweepBetaSource.app s)
    (ArithmeticUniformSweepBetaSource.label s) (s 10) Zero out mark flag paid ok (ArithmeticLiftedPassInvariant.graphs _ _ _ _ ok)
    sc (and_intro _ _ _ post edge)).
 exact (at_bookings G K M R P p q e mid len v pass d n a t out (r 7) (s 7) (r 8) mark (s 10) flag h z x W T
     (right_booking G R P p q d old s r site edges kids) closed w tb time depth physical previous mk cash mm normal actual mt copy).
Qed.
End ArithmeticDevelopedOperandClock.
Print Assumptions ArithmeticDevelopedOperandClock.right_child.
Print Assumptions ArithmeticDevelopedOperandClock.body.
Print Assumptions ArithmeticDevelopedOperandClock.at_bookings.
