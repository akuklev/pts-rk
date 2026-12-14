(** Read a registered input and its first physical successor to the same
    endpoint. The successor's booking is already in the smaller history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticProjectedNormalSweeps
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSourceLocations
 ArithmeticTypedSourceParallelContractum ArithmeticDevelopedTerminalRow ArithmeticDevelopedTerminalRead ArithmeticDevelopedJoinedWindowRead
 ArithmeticDevelopedJoinedSweepHistory ArithmeticDevelopedProjectedPrice ArithmeticDevelopedOperandClock ArithmeticDevelopedCompactPackage
 ArithmeticTypedSourceApplicationReadback ArithmeticReadbackWitness ArithmeticLambdaWorkerProfile ArithmeticDevelopedReadbackAgreement
 ArithmeticTypedSourcePackets ArithmeticBinaryConstructors ArithmeticCapturedBetaEndpoint ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticDevelopedEarlierCalleeRead ArithmeticDevelopedClassifierWindow ArithmeticDevelopedRegisteredSweepRead ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRegisteredTyping
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedSourcePolicy ArithmeticSelectedStampWitness
 ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport ArithmeticModelCarrier ArithmeticFusedSelectedQuerySource ArithmeticRankStampNodes
 ArithmeticCapturedBinderRows ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticDevelopedBookedChart ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticDevelopedHistoryClock ArithmeticFusedOccurrenceCopyPolicy ArithmeticTypedModelSyntax ArithmeticDevelopedClassifierTables
 ArithmeticDevelopedClassifierCost ArithmeticFusedPathDeclarationSquarePrice ArithmeticDevelopedProjectedHistory ArithmeticFusedSymbolicPlateauSweep.
Module ArithmeticDevelopedRegisteredInputRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation rm := rename_parameters. Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rr := ArithmeticParallelPassObservation.ren. Local Abbreviation act := ArithmeticParallelPassBounds.acted.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value. Local Abbreviation start := ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation src := ArithmeticProjectedSweepWindow.source. Local Abbreviation paid := ArithmeticProjectedSweepWindow.paid.
Local Abbreviation funded := ArithmeticDevelopedCompactPackage.funded. Local Abbreviation ready := ArithmeticParallelPassBounds.ready.
Local Abbreviation readable := ArithmeticTypedSourceApplicationReadback.readable. Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation choice := ArithmeticProjectedSweepTerms.result. Local Abbreviation tail := ArithmeticDevelopedTerminalRow.terminal.
Local Abbreviation shared := ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation scoped := ArithmeticProjectedRawInput.scoped.
Local Abbreviation edge := ArithmeticParallelPassObservation.obs. Local Abbreviation frame := ArithmeticParallelPassObservation.frame.
Local Opaque iterate.

Local Lemma at_trace G K e mid len v pass n x used z H
 (win:paid G e mid len v) (tables:derives G (ready (dst v) pass))
 (fits:derives G (Le (Add n x) (start mid))) (scope:scoped G n x)
 (walk:derives G (choice (dst v) pass n x used z H)) (normal:derives G (nf K n z))
 (mk:derives G (conditions K)) (cash:derives G (funded v K)) : derives G (readable K n x z).
Proof.
 pose (pkg:=ArithmeticDevelopedJoinedWindowRead.package_scoped G e mid len v pass K n x z used H win tables fits scope walk mk normal).
 eapply (ArithmeticDevelopedOperandClock.install_read G K v n x z _ _ mk cash pkg (ArithmeticDevelopedProjectedPrice.fee _ _ _ _ _ _ _ _ walk)).
 intros J f h more rd;rewrite ArithmeticTypedSourceApplicationReadback.readable_rename;eapply ArithmeticReadbackWitness.introduce;exact rd.
Qed.

Local Lemma across G K e mid len v pass c n x y d z H
 (win:paid G e mid len v) (tables:derives G (ready (dst v) pass)) (time:derives G (Le (Succ d) len))
 (fits:derives G (Le (Add n x) (start mid))) (scope:scoped G n x)
 (machine:derives G (frame c)) (step:derives G (edge c n x y))
 (rest:derives G (choice (dst v) pass n y d z H)) (normal:derives G (nf K n z))
 (mk:derives G (conditions K)) (cash:derives G (funded v K)) : derives G (readable K n x z).
Proof.
 eapply (ArithmeticDevelopedJoinedWindowRead.walk_scoped G e mid len v pass n x (Succ d) _ win time tables fits scope).
 intros J f u L more walk;unfold dst in walk;rewrite iterate_rename in walk.
 pose (p:=act f pass). pose (M:=dst (rn f v)). pose (q:=shared M p).
 pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite iterate_rename in tb.
 pose (mq:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tb).
 pose proof (more _ rest) as r0;rewrite ArithmeticProjectedSweepTerms.result_ren in r0;unfold dst in r0;rewrite iterate_rename in r0.
 pose (same:=ArithmeticDevelopedJoinedSweepHistory.from_tail J q q (rr f c) (rn f n) (rn f x) u (rn f y) (rn f y) (rn f z)
   (Succ (rn f d)) (rn f d) L mq mq ltac:(lift more machine ArithmeticParallelPassObservation.frame_rename)
   ltac:(lift more step ArithmeticParallelPassObservation.obs_rename) (eq_reflexivity _ _) (eq_reflexivity _ _) (and_left _ _ _ walk)
   (ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _ (and_left _ _ _ r0))).
 assert (w0:derives J (choice M p (rn f n) (rn f x) (Succ (rn f d)) (rn f z) L)).
 { apply and_intro;[exact (ArithmeticFusedSymbolicPlateauSweep.rename_history J q _ _ _ _ _ _ _ (eq_reflexivity _ _) same (and_left _ _ _ walk))|].
   eapply left_equality;[exact (addition_right _ _ _ (rn f n) same)|exact (and_right _ _ _ walk)]. }
 rewrite ArithmeticTypedSourceApplicationReadback.readable_rename.
 pose proof (more _ fits) as size;cbn [rename_formula rename_term] in size;unfold start in size;rewrite iterate_rename in size.
 eapply (at_trace J (rm f K) _ (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f v) p _ _ _ _ L
    (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more win) tb size (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more scope) w0);
   first [lift more normal ArithmeticHereditaryNormalSyntax.normal_rename|lift more mk conditions_rename|lift more cash ArithmeticDevelopedCompactPackage.funded_ren].
Qed.
Local Lemma open_readable G K n x z goal (known:derives G (readable K n x z))
 (use:forall J f h,mv G J f -> derives J (read (rm f K) (rn f n) (rn f x) h (rn f z)) -> derives J (rename_formula f goal)) :
 derives G goal.
Proof.
 eapply ex_elim;[exact known|].
 match goal with |- derives (?F::?L) _ =>
   eapply (use (F::L) S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G F));exact (and_right _ _ _ (here L F)) end.
Qed.

(** Keep the endpoint named by the caller's own read of the successor. *)
Theorem before G K M e mid len after len1 v pass c n x y d z script
 (win:paid G e mid len v) (next:paid G e after len1 v) (tables:derives G (ready (dst v) pass))
 (time:derives G (Le (Succ d) len)) (fits:derives G (Le (Add n x) (start mid))) (fits1:derives G (Le (Add n y) (start after)))
 (sc:scoped G n x) (sc1:scoped G n y) (machine:derives G (frame c)) (step:derives G (edge c n x y))
 (remaining:derives G (tail K (dst v) (pass 4) n y d)) (mk:derives G (conditions K)) (cash:derives G (funded v K))
 (mm:derives G (conditions M)) (known:derives G (read M n y script z)) : derives G (readable K n x z).
Proof.
 eapply (ArithmeticDevelopedTerminalRow.open_terminal G K (dst v) pass n y d _ remaining).
 intros J f v0 H more rest normal;unfold dst in rest;rewrite iterate_rename in rest.
 pose (K1:=rm f K);pose (M1:=rm f M);pose (p:=act f pass).
 pose (uk:=ltac:(lift more mk conditions_rename):derives J (conditions K1)).
 pose (um:=ltac:(lift more mm conditions_rename):derives J (conditions M1)).
 pose (money:=ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren):derives J (funded (rn f v) K1)).
 pose (w0:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more win).
 pose (w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more next).
 pose (s0:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more sc).
 pose (s1:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more sc1).
 pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite iterate_rename in tb.
 pose proof (more _ fits) as f0;pose proof (more _ fits1) as f1;cbn [rename_formula rename_term] in f0,f1;unfold start in f0,f1;rewrite iterate_rename in f0,f1.
 pose (payment:=at_trace J K1 _ (ArithmeticSourceLocations.moved f after) (rn f len1) (rn f v) p _ _ _ v0 H w1 tb f1 s1 rest normal uk money).
 assert (same:derives J (Eq v0 (rn f z))).
 { eapply (open_readable J K1 _ _ _ _ payment);intros L g h later actual;cbn [rename_formula].
   pose proof (more _ known) as r;rewrite ArithmeticTypedSourcePackets.read_rename in r.
   eapply (ArithmeticDevelopedReadbackAgreement.agree L (rm g K1) (rm g M1) true _ _ h (rn g (rn f script)));
    first [lift later uk conditions_rename|lift later um conditions_rename|exact actual|lift later r ArithmeticTypedSourcePackets.read_rename]. }
 pose (shared0:=shared (dst (rn f v)) p).
 assert (trace:derives J (choice (dst (rn f v)) p (rn f n) (rn f y) (rn f d) (rn f z) H)).
 { apply and_intro;[exact (ArithmeticFusedSymbolicPlateauSweep.rename_history J shared0 _ _ _ _ _ _ _ (eq_reflexivity _ _) same (and_left _ _ _ rest))|].
   eapply left_equality;[exact (addition_right _ _ _ (rn f n) same)|exact (and_right _ _ _ rest)]. }
 rewrite ArithmeticTypedSourceApplicationReadback.readable_rename.
 eapply (across J K1 _ (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f v) p (rr f c) _ _ _ _ _ H
    w0 tb (more _ time) f0 s0 ltac:(lift more machine ArithmeticParallelPassObservation.frame_rename)
    ltac:(lift more step ArithmeticParallelPassObservation.obs_rename) trace ltac:(eapply ArithmeticFactTransport.transport;[|exact normal];repeat first[split|apply eq_reflexivity|exact same|exact tt]) uk money).
Qed.
Local Definition after_sweep mid := ArithmeticDevelopedClassifierWindow.child mid (ArithmeticSourceLocations.seed mid)
 (ArithmeticSourceLocations.raw mid) (ArithmeticSourceLocations.normal mid) (ArithmeticSourceLocations.worker mid) (ArithmeticSourceLocations.entry mid).
Local Abbreviation booking := ArithmeticDevelopedBookedChart.booked. Local Abbreviation tree := ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation previous R P p v pass d := (ArithmeticDevelopedHistoryClock.line (ArithmeticFusedOccurrenceCopyPolicy.observed R P)
 p (ArithmeticParallelPassBounds.runs (dst v)) (pass 4) d).
Local Abbreviation val := ArithmeticProjectedRawInput.value. Local Abbreviation offer := ArithmeticDevelopedCompactPackage.offer.
Theorem at_copy G K M R P p q e mid len v pass n k u t x y d l g h script z goal
 (win:paid G e mid (Succ len) v) (tables:derives G (ready (dst v) pass)) (time:derives G (Le d len))
 (nd:derives G (Le n (iterate 11 (src mid)))) (raw:val G (iterate 11 (src mid)) n k u t x)
 (step:derives G (edge q n x y)) (child:derives G (booking p q d n y l g h)) (live:derives G (tree R p n y l))
 (history:derives G (previous R P p v pass d)) (mk:derives G (conditions K)) (cash:derives G (funded v K))
 (mm:derives G (conditions M)) (known:derives G (read M n y script z)) (use:offer G K n k u t x z goal):derives G goal.
Proof.
 pose (m1:=after_sweep mid).
 assert (w1:paid G e m1 len v).
 { apply ArithmeticDevelopedClassifierWindow.predecessor;[exact win|].
   eapply transitive;[exact (ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ win)|apply increasing]. }
 pose (raw_model:=ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ raw).
 pose (xscope:=ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ raw).
 pose (fields:=and_right _ _ _ (and_right _ _ _ child)).
 pose (bank:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ child)))).
 pose (yscope:=existT _ (p 1) (existT _ (p 3) (and_left _ _ _ bank,and_left _ _ _ fields)) : scoped G n y).
 pose (machine:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ child))))).
 assert (xfit:derives G (Le (Add n x) (start mid))).
 { eapply transitive;[eapply sum_bound;[eapply transitive;[exact nd|apply increasing]|exact (ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ raw)]|].
   unfold start,src;rewrite <-!iterate_add;apply height_monotone;lia. }
 pose (yfit:=ArithmeticDevelopedEarlierCalleeRead.sweep_size G (dst v) pass q n x y (start mid) tables machine
    (ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ win) xfit xscope step).
 pose (row0:=ArithmeticDevelopedTerminalRead.from_chart G K R P p q e m1 len v pass n y d l g h w1 tables time yscope yfit child live history mk cash).
 pose (rd:=before G K M e mid (Succ len) m1 len v pass q n x y d z script win w1 tables (ArithmeticSuccessorDeductions.successor_monotone _ _ _ time)
     xfit yfit xscope yscope machine step row0 mk cash mm known).
 assert (size:derives G (Le (iterate 153 (iterate 11 (src mid))) (syntax_bound K))).
 { unfold src;rewrite <-!iterate_add;exact (ArithmeticDevelopedCompactPackage.syntax_capacity (153+11+256) ltac:(lia) win cash). }
 pose (copied:=ArithmeticModelCarrier.original_fact G _ (syntax_bound K) _ (syntax_table K) Substitute [k;u;t;x] size raw_model (original_model _ _ mk)
      (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ raw)).
 eapply (open_readable G K n x z _ rd);intros J f b more paid0.
 eapply (use J f b more);apply and_intro;[lift more copied fact_rename|exact paid0].
Qed.
(** Specialize to the input term and copied syntax at the original address.
    The raw table is constructed inside the arithmetic deduction. *)
Theorem registered G K M R P p q e mid len peak pass n X Z F w I U D V C oh th addr t W l init il g hf x y mark d yl yg yh script z goal
 (a:=ArithmeticDevelopedPhysicalQueryMotive.address n addr)(Q:=ArithmeticSelectedStampWitness.obs X)
 (auth:derives G (ArithmeticDevelopedSourcePolicy.facts X Z F w I U D V C oh th))
 (level:derives G (Eq n (w 3))) (cut:derives G (Le (w 4) n))
 (small:derives G (Le (normal_bound Q) (iterate 11 (src mid))))
 (node:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z F w a t l init il W g hf))
 (track:ArithmeticDevelopedRegisteredChildren.track G p (a 4) init il n x mark)
 (win:paid G e mid (Succ len) peak) (tables:derives G (ready (dst peak) pass)) (time:derives G (Le d len))
 (step:derives G (edge q n x y)) (child:derives G (booking p q d n y yl yg yh)) (live:derives G (tree R p n y yl))
 (history:derives G (previous R P p peak pass d)) (mk:derives G (conditions K)) (cash:derives G (funded peak K))
 (mm:derives G (conditions M)) (known:derives G (read M n y script z)) (use:offer G K n (w 4) (w 5) t x z goal):derives G goal.
Proof.
 pose (op:=ArithmeticDevelopedRegisteredSweepRead.substitution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ auth level node track).
 pose (stock:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose (operand:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ auth)).
 assert (rep:derives G (ArithmeticTypedEnvironmentSyntax.typing Q n D (w 5) V)).
 { eapply ArithmeticFactTransport.transport;[|exact operand];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact level]. }
 pose (depth:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 rep) small).
 eapply (ArithmeticDevelopedRegisteredSweepRead.typed_raw G Q (iterate 11 (src mid)) n (w 4) D (a 1) (w 5) V t W x
    ((ArithmeticFusedSelectedQuerySource.box w)0) ((ArithmeticFusedSelectedQuerySource.box w)1) _
    (and_left _ _ _ (and_right _ _ _ auth)) rep (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ node))) cut small
    (and_left _ _ _ (ArithmeticDevelopedRegisteredOperandCopy.copies stock)) op).
 intros J f more raw;rewrite iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in raw.
 pose proof (more _ depth) as nd;cbn [rename_formula] in nd;rewrite iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in nd.
 pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite iterate_rename in tb.
 pose proof (more _ history) as hi;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in hi;unfold dst in hi;rewrite iterate_rename in hi.
 eapply (at_copy J (rm f K) (rm f M) R P (rr f p) (rr f q) _ (ArithmeticSourceLocations.moved f mid) (rn f len) (rn f peak) (act f pass)
   (rn f n) (rn f (w 4)) (rn f (w 5)) (rn f t) (rn f x) (rn f y) (rn f d) (rn f yl) (rn f yg) (rn f yh) (rn f script) (rn f z) _
   (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more win) tb (more _ time) nd raw
   ltac:(lift more step ArithmeticParallelPassObservation.obs_rename) ltac:(lift more child ArithmeticDevelopedBookedChart.booked_ren)
   ltac:(lift more live ArithmeticFusedOccurrenceCopyTreeLive.good_ren) hi ltac:(lift more mk conditions_rename)
   ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren) ltac:(lift more mm conditions_rename) ltac:(lift more known ArithmeticTypedSourcePackets.read_rename)).
 intros L j h later rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rd.
 exact (use L _ h (ArithmeticSourceStageSelection.compose _ _ _ _ _ more later) rd).
Qed.
End ArithmeticDevelopedRegisteredInputRead.
Print Assumptions ArithmeticDevelopedRegisteredInputRead.before.
Print Assumptions ArithmeticDevelopedRegisteredInputRead.at_copy.
Print Assumptions ArithmeticDevelopedRegisteredInputRead.registered.
