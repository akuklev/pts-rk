(** Launch a paid lambda classifier using only the eight fields quantified
    by its induction row. Construct the head declaration and the signed
    source in their own observers before reading the selected chart. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticOrderDeductions ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticProjectedNormalSweeps ArithmeticProjectedSweepWindow ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticParallelPassBounds
 ArithmeticTypedSourceParallelContractum ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows
 ArithmeticUniformSweepSite ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedIndexedEndpoint ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedQuerySource
 ArithmeticDevelopedTreeInclusion ArithmeticDevelopedQueryInclusion ArithmeticDevelopedSourcePolicy ArithmeticDevelopedDeclarationGate
 ArithmeticDevelopedDeclarationPolicy ArithmeticFusedSelectedQueryPolicy ArithmeticDevelopedDeclarationLink ArithmeticDevelopedCompactPackage ArithmeticDevelopedBookedRead ArithmeticDevelopedBookedChart
 ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPath ArithmeticFusedOccurrenceCopyTreeLive ArithmeticDevelopedHistoryClock ArithmeticDevelopedReadTreeBookedRows ArithmeticDevelopedProjectedHistory.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticHereditaryNormalSyntax
 ArithmeticSourceBinderOffsets ArithmeticWorkerBodyLabelledLambda ArithmeticFusedCompactVariableOrigin ArithmeticSelectedDeclarationHead
 ArithmeticFusedSelectedIndexedSigned ArithmeticSelectedStampLeaves ArithmeticTypingOffsetParameters ArithmeticTypingShiftSetup ArithmeticProjectedNormalInputs
 ArithmeticFusedSelectedIndexedInitialize ArithmeticTypedModelSyntax ArithmeticDevelopedClassifierTables ArithmeticDevelopedPhysicalOperandJoint ArithmeticDevelopedClassifierRow ArithmeticDevelopedClassifierSource ArithmeticDevelopedTerminalRow ArithmeticDevelopedTerminalRead
 ArithmeticDevelopedSweepPredecessor ArithmeticDevelopedLocatedGradeClock ArithmeticDevelopedDomainGradeClock ArithmeticDevelopedDomainGradeCases ArithmeticDevelopedTerminalBase.
Module ArithmeticDevelopedClassifierLaunch.
Import StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation tbl:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation permit:=ArithmeticDevelopedDeclarationGate.permit. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation line:=ArithmeticDevelopedHistoryClock.line.
Local Abbreviation booked:=ArithmeticDevelopedBookedChart.booked. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation chart:=ArithmeticFusedSelectedIndexedSupply.observer. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation offer:=ArithmeticDevelopedBookedRead.offer. Local Abbreviation loc:=ArithmeticFusedSelectedIndexedEndpoint.located.
Local Abbreviation fund:=ArithmeticDevelopedCompactPackage.funded. Local Opaque iterate.


Local Abbreviation terminal := ArithmeticDevelopedTerminalRow.terminal.
Local Abbreviation subject := ArithmeticDevelopedClassifierRow.subject.
Local Abbreviation prev := ArithmeticDevelopedLocatedGradeClock.preceding.
Local Abbreviation xt := (binary GExtend). Local Abbreviation lam := (binary TLam).
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation sorted := ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation ss := ArithmeticTypingShiftSetup.rename_parameters.
Local Abbreviation os := ArithmeticTypingOffsetParameters.rename_parameters.

Local Abbreviation endpoint := ArithmeticFusedSelectedIndexedEndpoint.use_at.
Local Abbreviation coordinates := ArithmeticFusedSelectedIndexedEndpoint.source_position.
Definition address (keep_source:bool) k C V D u t T:=ArithmeticFusedSelectedIndexedEndpoint.address_for
 (if keep_source then ArithmeticFusedSelectedIndexedEndpoint.source_terms else ArithmeticFusedSelectedIndexedEndpoint.declaration)
 k C V D u t T.
Definition source_certificate X Z P w Q U D V T oh th :=
 And (ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th) (ArithmeticDevelopedDeclarationPolicy.law X w V).
Definition preceding_at G R X v pass n key y d := forall J f Z P w base Q U D V T oh th mark flag,
 let Y:=rx f X in let p:=chart base Q U(cap Y w) in let q:=sh(dst(rn f v))(act f pass) in
 let pol:=permit Y Z P w base Q U D V T oh th in mv G J f ->
 coordinates true key w D V T n f ->
 derives J(source_certificate Y Z P w Q U D V T oh th) ->
 derives J (ArithmeticFusedSelectedIndexedInitialize.origin Y Z w p D V T (rn f y) mark (rn f d) oh th Zero flag) ->
 derives J (booked p q (rn f d) (rn f n) (rn f y) mark Zero flag) ->
 derives J (allowed pol p q) -> derives J (good (fixed R) p (rn f n) (rn f y) mark) ->
 derives J (line (clocked (fixed R) pol) p (ArithmeticParallelPassBounds.runs (dst (rn f v))) (rn f (pass 4)) (rn f d)).
Theorem booking keep_source R (inside : ArithmeticDevelopedQueryInclusion.included seed R) G K X e mid len v pass n k C V D0 u t T0 y d
 (w0 : win G e mid len v) (tab : derives G (tbl (dst v) pass)) (nn : derives G (Le n (src mid)))
 (raw : val G (src mid) n k u t y) (time : derives G (Le d len))
 (previous : preceding_at G R X v pass n (address keep_source k C V D0 u t T0) y d) (mk : derives G (conditions K)) (cash : derives G (fund v K))
 (registered : derives G (ArithmeticDevelopedDeclarationLink.declared (obs X) n k C V)) :
 endpoint true (address keep_source k C V D0 u t T0) G X (sh (dst v) pass) n y d (terminal K (dst v) (pass 4) n y d).
Proof.
 intros J f control Z P w base Q U D V0 T mark oh th flag more same size;cbn zeta;intros path cost table aux orig current tree law.
 pose(Y:=rx f X);pose(q:=sh(dst(rn f v))(act f pass));pose(p:=chart base Q U(cap Y w)).
 assert(eq:forall i,control i=q i)by(intro i;rewrite same;apply ArithmeticDevelopedBookedRead.control).
 rewrite(ArithmeticDevelopedBookedRead.booked_control _ _ _ _ _ _ _ _ _ eq)in current.
 pose(pol:=permit Y Z P w base Q U D V0 T oh th).
 assert (located0:coordinates true (loc k C V) w D V0 T n f).
 { destruct keep_source;[destruct size as [geo [ix [ctx [ty0 rest]]]];exact (conj geo (conj ix (conj ctx ty0)))|exact size]. }
 destruct located0 as [[at_depth child] [at_index [at_context at_type]]].
 assert (level:derives J(ArithmeticDevelopedSourcePolicy.depth w)) by
   (unfold ArithmeticDevelopedSourcePolicy.depth;rewrite child;apply eq_reflexivity).
 assert (link:derives J(ArithmeticDevelopedDeclarationLink.declared (obs Y)(w 3)(w 4)(w 1)V0)) by
   (rewrite at_depth,at_index,at_context,at_type;lift more registered ArithmeticDevelopedDeclarationLink.declared_ren).
 pose(data:=ArithmeticDevelopedSourcePolicy.collect J Y Z P w base Q U D V0 T (rn f y) mark (rn f d) oh th Zero flag path cost table aux orig law).
 pose(decl:=ArithmeticDevelopedDeclarationPolicy.purchase J Y w V0 (and_left _ _ _ orig) level link).
 assert(access:derives J(allowed pol p q)) by
   (apply ArithmeticFusedSelectedQueryPolicy.install;exact (and_intro _ _ _ (and_intro _ _ _ level data) decl)).
 pose(mem:=ArithmeticDevelopedTreeInclusion.transfer J seed R inside _ _ _ _ tree).
 pose(clock:=previous J f Z P w base Q U D V0 T oh th mark flag more size (and_intro _ _ _ data decl) orig current access mem).
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w0).
 pose(v1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more raw);rewrite ArithmeticProjectedNormalSweeps.source_ren in v1.
 pose proof(more _ nn)as n1;cbn[rename_formula]in n1;rewrite ArithmeticProjectedNormalSweeps.source_ren in n1.
 pose proof(more _ tab)as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite iterate_rename in tb.
 pose(cash1:=ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren):derives J(fund(rn f v)(rm f K))).
 rewrite ArithmeticDevelopedTerminalRow.terminal_ren;unfold dst;rewrite iterate_rename.
 eapply (ArithmeticDevelopedTerminalRead.from_chart J (rm f K) (fixed R) pol p q _ (moved f mid) (rn f len) (rn f v)
     (act f pass) (rn f n) (rn f y) (rn f d) mark Zero flag w1 tb (more _ time)
     (ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ v1) (ArithmeticDevelopedProjectedHistory.raw_bound _ _ _ _ _ _ _ n1 v1)
     current mem clock ltac:(lift more mk conditions_rename) cash1).
Qed.

Theorem at_booking R (inside : ArithmeticDevelopedQueryInclusion.included seed R) G K X e mid len v pass n k C V u t y d
 (w0 : win G e mid len v) (tab : derives G (tbl (dst v) pass)) (nn : derives G (Le n (src mid)))
 (raw : val G (src mid) n k u t y) (time : derives G (Le d len))
 (previous : prev G R X v pass n y d) (mk : derives G (conditions K)) (cash : derives G (fund v K))
 (registered : derives G (ArithmeticDevelopedDeclarationLink.declared (obs X) n k C V)) :
 ArithmeticFusedSelectedIndexedEndpoint.use_at true (loc k C V) G X (sh (dst v) pass) n y d (terminal K (dst v) (pass 4) n y d).
Proof.
 eapply (booking false R inside G K X e mid len v pass n k C V Zero u t Zero y d w0 tab nn raw time);[|exact mk|exact cash|exact registered].
 intros J f Z P w base Q U D V0 T oh th mark flag;cbn zeta;intros more location facts origin;exact (previous J f Z P w base Q U D V0 T oh th mark flag more).
Qed.

(** All bounds for the inner induction are projections of the actual
    booking, including the permission installed on this query table. *)
Definition constructors G R X v pass n raw i := forall J f Z P w base Q U D V T oh th mark flag,
 let Y := rx f X in let p := chart base Q U (cap Y w) in let q := sh (dst (rn f v)) (act f pass) in
 let policy := permit Y Z P w base Q U D V T oh th in mv G J f ->
 derives J (booked p q (rn f i) (rn f n) (rn f raw) mark Zero flag) ->
 derives J (allowed policy p q) -> derives J (good (fixed R) p (rn f n) (rn f raw) mark) ->
 ArithmeticDevelopedSweepPredecessor.constructors J (clocked (fixed R) policy) p q (rn f i).

Lemma history G R X v pass n raw i (handle : constructors G R X v pass n raw i) : prev G R X v pass n raw i.
Proof.
 intros J f Z P w base Q U D V T oh th mark flag;cbn zeta;intros more book access tree.
 pose (p := chart base Q U (cap (rx f X) w)). pose (q := sh (dst (rn f v)) (act f pass)).
 pose (policy := permit (rx f X) Z P w base Q U D V T oh th).
 pose (active := and_left _ _ _ (and_right _ _ _ book)).
 pose (enabled := ArithmeticFusedOccurrenceCopyPolicy.permit J (fixed R) policy p q
      (and_left _ _ _ (and_right _ _ _ active)) access (and_left _ _ _ book)).
 exact (ArithmeticDevelopedSweepPredecessor.histories J (clocked (fixed R) policy) p q (rn f i) (rn f i)
      (and_left _ _ _ active) enabled (handle J f Z P w base Q U D V T oh th mark flag more book access tree) (reflexive _ _)).
Qed.

Definition at_head G P R v pass n D A raw i := forall J f X, mv G J f ->
 derives J (ArithmeticSelectedStampLeaves.ready X) -> derives J (ArithmeticTypedSourceTransfer.includes (rm f P) (obs X)) ->
 derives J (ArithmeticDevelopedDeclarationLink.declared (obs X) (rn f n) Zero (xt (rn f D) (rn f A)) (rn f A)) ->
 constructors J R X (rn f v) (act f pass) (rn f n) (rn f raw) (rn f i).

Definition at_source G P R v pass n D A raw i := forall J f X r0 n0 t0 h0, mv G J f ->
 derives J (ArithmeticSelectedStampLeaves.ready X) -> derives J (ArithmeticTypedSourceTransfer.includes (rm f P) (obs X)) ->
 derives J (ArithmeticDevelopedDeclarationLink.declared (obs X) (rn f n) Zero (xt (rn f D) (rn f A)) (rn f A)) ->
 obs X = ArithmeticTypedModelSyntax.instance (ArithmeticDevelopedClassifierTables.bill (rm f P)) r0 n0 t0 h0 ->
 derives J (ArithmeticDevelopedClassifierTables.stored (ArithmeticTypedModelSyntax.storage (ArithmeticDevelopedClassifierTables.bill (rm f P))) r0 n0 t0 h0) ->
 constructors J R X (rn f v) (act f pass) (rn f n) (rn f raw) (rn f i).

(** The local clock can inspect the particular signed substitution booked by
    this source, with its original context, operand, body, and result type. *)
Definition source_clock keep_source G P R v pass n D z A C cb raw i := forall J f X r0 n0 t0 h0, mv G J f ->
 derives J (ArithmeticSelectedStampLeaves.ready X) -> derives J (ArithmeticTypedSourceTransfer.includes (rm f P) (obs X)) ->
 derives J (ArithmeticDevelopedDeclarationLink.declared (obs X) (rn f n) Zero (xt (rn f D) (rn f A)) (rn f A)) ->
 obs X = ArithmeticTypedModelSyntax.instance (ArithmeticDevelopedClassifierTables.bill (rm f P)) r0 n0 t0 h0 ->
 derives J (ArithmeticDevelopedClassifierTables.stored (ArithmeticTypedModelSyntax.storage (ArithmeticDevelopedClassifierTables.bill (rm f P))) r0 n0 t0 h0) ->
 preceding_at J R X (rn f v) (act f pass) (rn f n)
  (address keep_source Zero (xt (rn f D) (rn f A)) (rn f A) (rn f D) (rn f z) (rn f C) (unary TSort (rn f cb))) (rn f raw) (rn f i).

Theorem lambda_with_clock keep_source R (inside : ArithmeticDevelopedQueryInclusion.included seed R) G P K e mid len v rawTable pass n D z A C ca i cb raw L body
 (mp : derives G (conditions P)) (mk : derives G (conditions K)) (cash : derives G (fund v K))
 (window : win G e mid len v) (time : derives G (Le i len)) (tables : derives G (tbl (dst v) pass))
 (storage : derives G (ArithmeticCheckerFacts.model (iterate 153 (src mid)) rawTable (Succ (iterate 153 (src mid)))))
 (input : derives G (subject P n D z A C ca i cb)) (source : derives G (ArithmeticDevelopedClassifierRow.source K (src mid) rawTable n z C raw))
 (literal : derives G (Eq z (lam L body))) (clock : source_clock keep_source G P R v pass n D z A C cb raw i) :
 derives G (terminal K (dst v) (pass 4) n raw i).
Proof.
 pose (arg := and_left _ _ _ input). pose (dt := and_right _ _ _ arg). pose (nd := and_right _ _ _ (and_left _ _ _ dt)).
 pose (operand := and_left _ _ _ arg). pose (grade := and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ dt)) (and_right _ _ _ dt)
       : derives G (sorted P n D A ca i)).
 pose (raw0 := ArithmeticDevelopedClassifierRow.value_at _ _ _ _ _ _ _ _ mk storage source).
 assert (scope : ArithmeticProjectedRawInput.scoped G n z).
 { exists (syntax_bound K),(syntax_table K);split;[exact (original_model _ _ mk)|exact (and_left _ _ _ (and_right _ _ _ source))]. }
 eapply (ArithmeticDevelopedClassifierTables.at_head G P _ mp);intros J f X S F S1 r0 n0 t0 h0 m setup sm fm ready head eqM stored.
 rewrite ArithmeticDevelopedTerminalRow.terminal_ren;unfold dst;rewrite iterate_rename.
 pose (P1 := rm f P). pose (M := obs X).
 pose proof (m _ literal) as lit;cbn [rename_formula] in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 pose (ep := ltac:(lift m operand ArithmeticFusedCompactVariableOrigin.typed_ren) : derives J (typed P1 (rn f n) (rn f D) (rn f z) (rn f A))).
 pose (np := ltac:(lift m nd ArithmeticHereditaryNormalSyntax.normal_rename) : derives J (nf P1 (rn f n) (rn f A))).
 pose (st := ltac:(lift m grade ArithmeticWorkerBodyLabelledLambda.sorted_rename) : derives J (sorted P1 (rn f n) (rn f D) (rn f A) (rn f ca) (rn f i))).
 pose (mp1 := ltac:(lift m mp conditions_rename) : derives J (conditions P1)). pose (mm := and_left _ _ _ ready).
 pose (link := ArithmeticDevelopedPhysicalOperandJoint.binder_link J P1 M S F (rn f n) (rn f D) (rn f A) (rn f z) (rn f L) (rn f body) (rn f ca) (rn f i)
       mp1 mm setup sm fm np st ep lit).
 assert (root : ArithmeticFusedSelectedIndexedSigned.root J X (rn f n) Zero (xt (rn f D) (rn f A)) (rn f D) (rn f A) (rn f L) (rn f ca)).
 { intros H g B more sh0;rewrite ArithmeticBinaryConstructors.binary_rename.
   exact (ArithmeticDevelopedPhysicalOperandJoint.at_shape H (rm g P1) (rm g M) (ss g S) (os g F) _ _ _ _ B _ _
      ltac:(lift more mp1 conditions_rename) ltac:(lift more setup ArithmeticSelectedDeclarationHead.inputs_ren)
      ltac:(lift more sm ArithmeticTypedSourceTransfer.includes_rename) ltac:(lift more fm ArithmeticTypedSourceTransfer.includes_rename)
      ltac:(lift more np ArithmeticHereditaryNormalSyntax.normal_rename) ltac:(lift more st ArithmeticWorkerBodyLabelledLambda.sorted_rename) sh0). }
 pose proof (m _ input) as input1;rewrite ArithmeticDevelopedClassifierRow.subject_ren in input1.
 pose (inputM := ArithmeticDevelopedClassifierSource.copy_subject _ _ _ _ _ _ _ _ _ _ _ sm input1).
 pose (argM := and_left _ _ _ inputM). pose (codM := and_right _ _ _ inputM).
 pose (domM := and_right _ _ _ argM).
 pose (track := ArithmeticSelectedDeclarationHead.introduce J S1 (ArithmeticSelectedStampWitness.prefixes X) M (rn f n) (rn f D) (rn f A) (rn f ca) (rn f i) head
      (and_right _ _ _ (and_left _ _ _ domM)) (and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ domM)) (and_right _ _ _ domM))).
 pose proof (m _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite iterate_rename in tb.
 pose proof (m _ (and_left _ _ _ source)) as depth;cbn [rename_formula] in depth;rewrite ArithmeticProjectedNormalSweeps.source_ren in depth.
 pose (value := ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw0);rewrite ArithmeticProjectedNormalSweeps.source_ren in value.
 eapply (ArithmeticFusedSelectedIndexedSigned.at_value_mode true (if keep_source then ArithmeticFusedSelectedIndexedEndpoint.source_terms else ArithmeticFusedSelectedIndexedEndpoint.declaration) J X S1 (rn f n) Zero (xt (rn f D) (rn f A)) (rn f D) (rn f C) (rn f cb)
      (rn f z) (rn f A) (rn f ca) (rn f i) (rn f i) (src (moved f mid)) (sh (dst (rn f v)) (act f pass)) (rn f raw)
      (rn f L) (rn f body) (rn f ca) _ ready head (and_right _ _ _ codM) (and_left _ _ _ codM) track argM lit (zero _ _) (reflexive _ _)
      (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope) value (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ tb) root).
 exact (booking keep_source R inside J (rm f K) X _ (moved f mid) (rn f len) (rn f v) (act f pass) (rn f n) Zero (xt (rn f D) (rn f A)) (rn f A) (rn f D)
     (rn f z) (rn f C) (unary TSort (rn f cb)) (rn f raw) (rn f i) (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m window) tb depth value (m _ time)
     (clock J f X r0 n0 t0 h0 m ready sm link eqM stored) ltac:(lift m mk conditions_rename) ltac:(lift m cash ArithmeticDevelopedCompactPackage.funded_ren) link).
Qed.
Definition head_clock (keep_source:bool) G P R v pass n D z A C cb raw i : Type :=
 if keep_source return Type then source_clock true G P R v pass n D z A C cb raw i else at_source G P R v pass n D A raw i.
Lemma head_to_clock keep_source G P R v pass n D z A C cb raw i
 (handle:head_clock keep_source G P R v pass n D z A C cb raw i):
 source_clock keep_source G P R v pass n D z A C cb raw i.
Proof.
 destruct keep_source;[exact handle|].
 intros J f X r0 n0 t0 h0 more ready into decl model stored.
 pose (earlier:=history _ _ _ _ _ _ _ _ (handle J f X r0 n0 t0 h0 more ready into decl model stored)).
 intros H j Z F w base0 Q U D0 V T oh th mark flag;cbn zeta;intros later location facts origin.
 exact (earlier H j Z F w base0 Q U D0 V T oh th mark flag later).
Qed.

Theorem lambda_at R (inside : ArithmeticDevelopedQueryInclusion.included seed R) G P K e mid len v rawTable pass n D z A C ca i cb raw L body
 (mp : derives G (conditions P)) (mk : derives G (conditions K)) (cash : derives G (fund v K))
 (window : win G e mid len v) (time : derives G (Le i len)) (tables : derives G (tbl (dst v) pass))
 (storage : derives G (ArithmeticCheckerFacts.model (iterate 153 (src mid)) rawTable (Succ (iterate 153 (src mid)))))
 (input : derives G (subject P n D z A C ca i cb)) (source : derives G (ArithmeticDevelopedClassifierRow.source K (src mid) rawTable n z C raw))
 (literal : derives G (Eq z (lam L body))) (clock : at_source G P R v pass n D A raw i) :
 derives G (terminal K (dst v) (pass 4) n raw i).
Proof.
 eapply (lambda_with_clock false R inside G P K e mid len v rawTable pass n D z A C ca i cb raw L body
   mp mk cash window time tables storage input source literal).
 exact (head_to_clock false _ _ _ _ _ _ _ _ _ _ _ _ _ clock).
Qed.
Theorem lambda R (inside : ArithmeticDevelopedQueryInclusion.included seed R) G P K e mid len v rawTable pass n D z A C ca i cb raw L body
 (mp : derives G (conditions P)) (mk : derives G (conditions K)) (cash : derives G (fund v K))
 (window : win G e mid len v) (time : derives G (Le i len)) (tables : derives G (tbl (dst v) pass))
 (storage : derives G (ArithmeticCheckerFacts.model (iterate 153 (src mid)) rawTable (Succ (iterate 153 (src mid)))))
 (input : derives G (subject P n D z A C ca i cb)) (source : derives G (ArithmeticDevelopedClassifierRow.source K (src mid) rawTable n z C raw))
 (literal : derives G (Eq z (lam L body))) (clock : at_head G P R v pass n D A raw i) :
 derives G (terminal K (dst v) (pass 4) n raw i).
Proof.
 eapply (lambda_at R inside G P K e mid len v rawTable pass n D z A C ca i cb raw L body mp mk cash window time tables storage input source literal).
 intros J f X r0 n0 t0 h0 more ready sm link _ _;exact (clock J f X more ready sm link).
Qed.
Theorem at_model_input_with keep_source R (inside : ArithmeticDevelopedQueryInclusion.included seed R) G P K e mid len v rawTable pass n D z A C ca i cb raw
 (mp : derives G (conditions P)) (mk : derives G (conditions K)) (cash : derives G (fund v K)) (window : win G e mid len v) (time : derives G (Le i len))
 (tables : derives G (tbl (dst v) pass)) (storage : derives G (ArithmeticCheckerFacts.model (iterate 153 (src mid)) rawTable (Succ (iterate 153 (src mid)))))
 (input : derives G (subject P n D z A C ca i cb)) (source : derives G (ArithmeticDevelopedClassifierRow.source K (src mid) rawTable n z C raw))
 (heads : forall J f L body, mv G J f -> derives J (Eq (rn f z) (lam L body)) ->
   head_clock keep_source J (rm f P) R (rn f v) (act f pass) (rn f n) (rn f D) (rn f z) (rn f A) (rn f C) (rn f cb) (rn f raw) (rn f i)) :
 derives G (terminal K (dst v) (pass 4) n raw i).
Proof.
 eapply (ArithmeticDevelopedDomainGradeCases.split_result G z);intros J f more;rewrite ArithmeticDevelopedTerminalRow.terminal_ren.
 pose proof (more _ source) as checked;rewrite ArithmeticDevelopedClassifierSource.source_ren,ArithmeticProjectedNormalSweeps.source_ren in checked.
 pose proof (more _ input) as fields;rewrite ArithmeticDevelopedClassifierRow.subject_ren in fields.
 pose proof (more _ storage) as model;rewrite ArithmeticCheckerFacts.model_rename,iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in model.
 pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb|-*;rewrite iterate_rename in tb|-*.
 pose (funded := ltac:(lift more cash ArithmeticDevelopedCompactPackage.funded_ren) : derives J (fund (rn f v) (rm f K))).
 pose (mK := ltac:(lift more mk conditions_rename) : derives J (conditions (rm f K))).
 pose (mP := ltac:(lift more mp conditions_rename) : derives J (conditions (rm f P))).
 pose (win0 := ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 split.
 - intros L body shape;eapply (lambda_with_clock keep_source R inside J (rm f P) (rm f K) _ (moved f mid) (rn f len) (rn f v) (rn f rawTable) (act f pass)
    (rn f n) (rn f D) (rn f z) (rn f A) (rn f C) (rn f ca) (rn f i) (rn f cb) (rn f raw) L body mP mK funded win0 (more _ time) tb
    model fields checked shape). apply head_to_clock;exact (heads J f L body more shape).
 - intro neutral;exact (ArithmeticDevelopedTerminalBase.neutral J (rm f K) (rm f P) _ (moved f mid) (rn f len) (rn f v) (act f pass)
      (rn f n) (rn f z) (rn f C) (rn f raw) (rn f i) win0 (more _ time) tb (and_left _ _ _ checked)
      (ArithmeticDevelopedClassifierRow.value_at _ _ _ _ _ _ _ _ mK model checked) mK funded mP
      (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ fields))) (and_right _ _ _ (and_right _ _ _ fields)) neutral).
Qed.
Definition at_model_input := at_model_input_with false.
Theorem at_input R (inside : ArithmeticDevelopedQueryInclusion.included seed R) G K e mid len v rawTable pass n D z A C ca i cb raw
 (mk : derives G (conditions K)) (cash : derives G (fund v K)) (window : win G e mid len v) (time : derives G (Le i len))
 (tables : derives G (tbl (dst v) pass)) (storage : derives G (ArithmeticCheckerFacts.model (iterate 153 (src mid)) rawTable (Succ (iterate 153 (src mid)))))
 (input : derives G (subject K n D z A C ca i cb)) (source : derives G (ArithmeticDevelopedClassifierRow.source K (src mid) rawTable n z C raw))
 (heads : forall J f L body, mv G J f -> derives J (Eq (rn f z) (lam L body)) ->
   at_head J (rm f K) R (rn f v) (act f pass) (rn f n) (rn f D) (rn f A) (rn f raw) (rn f i)) :
 derives G (terminal K (dst v) (pass 4) n raw i).
Proof.
 eapply (at_model_input R inside G K K e mid len v rawTable pass n D z A C ca i cb raw mk mk cash window time tables storage input source).
 intros J f L body more shape H g X r0 n0 t0 h0 next ready sm link _ _.
 exact (heads J f L body more shape H g X next ready sm link).
Qed.
End ArithmeticDevelopedClassifierLaunch.
Print Assumptions ArithmeticDevelopedClassifierLaunch.lambda_at.
Print Assumptions ArithmeticDevelopedClassifierLaunch.at_model_input.
Print Assumptions ArithmeticDevelopedClassifierLaunch.at_booking.
Print Assumptions ArithmeticDevelopedClassifierLaunch.lambda.
Print Assumptions ArithmeticDevelopedClassifierLaunch.at_input.
Print Assumptions ArithmeticDevelopedClassifierLaunch.history.
Print Assumptions ArithmeticDevelopedClassifierLaunch.lambda_with_clock.
