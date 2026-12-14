(** At an enclosing application the two earlier child histories supply
    both normalized arguments of forward substitution interchange. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticCapturedBetaEndpoint ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticTypedSourceTransfer ArithmeticTermTowerBounds ArithmeticProjectedSweepWindow ArithmeticSourceLocations ArithmeticProjectedNormalSweeps
 ArithmeticProjectedRawInput ArithmeticDevelopedProjectedHistory ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticParallelPassExistence
 ArithmeticTypedSourceParallelDigitStep ArithmeticTypedSourceParallelDigitSyntax ArithmeticDevelopedEarlierOperand ArithmeticDevelopedOperandClock
 ArithmeticFusedCalleeReceipt ArithmeticFusedSelectedFiringSource ArithmeticDevelopedCompactPackage ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticCapturedBinderRows ArithmeticSelectedDeclarationHead ArithmeticNormalizedProgram
 ArithmeticDevelopedBookedChart ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedHistoryClock
 ArithmeticBinaryConstructors ArithmeticUniformSweepInduction ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweep
 ArithmeticRankedRedexProgram ArithmeticDevelopedEnclosingCallerChildren ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassStorage ArithmeticLiftedPassCases
 ArithmeticLiftedPassConstructors ArithmeticLiftedPassProgram ArithmeticDevelopedSweepPredecessor ArithmeticScopeViews ArithmeticCallBounds
 ArithmeticDevelopedClassifierCost ArithmeticDevelopedClassifierTables ArithmeticTypedModelSyntax ArithmeticFusedOccurrenceCopyChoice
 ArithmeticDevelopedRegisteredSweepRead ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedRegisteredTyping ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedSourcePolicy ArithmeticDevelopedEnclosingBodyQuery
 ArithmeticFusedSelectedQuerySource ArithmeticTypedEnvironmentSyntax ArithmeticRankStampNodes ArithmeticFusedSymbolicVariableDepth ArithmeticFusedOccurrenceCopyBetaEdge
 ArithmeticFactTransport ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMarkView ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticRankStampWitness ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedSignedMarkedPass ArithmeticDevelopedSignedNormal ArithmeticDevelopedBodyBudget ArithmeticDevelopedComponentChecker ArithmeticTreeDeductions ArithmeticUniformStampObservers ArithmeticLiftedPassInvariant ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticExponentLaws ArithmeticDevelopedClassifierWindow ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedEarlierCalleeRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term. Local Abbreviation rr := ArithmeticParallelPassObservation.ren. Local Abbreviation rm := rename_parameters.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends. Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation up := ArithmeticClauseFormula.up. Local Abbreviation block := ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation dst := ArithmeticProjectedSweepWindow.end_value. Local Abbreviation start := ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation scoped := ArithmeticProjectedRawInput.scoped. Local Abbreviation run := ArithmeticParallelPassBounds.runs.
Local Abbreviation ready := ArithmeticParallelPassBounds.ready. Local Abbreviation obs := ArithmeticParallelPassObservation.obs.
Local Abbreviation paid := ArithmeticProjectedSweepWindow.paid. Local Abbreviation budget := ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation bounds := ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation radius := ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation included := ArithmeticTypedSourceTransfer.includes. Local Abbreviation clocked := ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation receipt Q p q d n t l g h :=
 (And (ArithmeticDevelopedBookedChart.booked p q d n t l g h) (ArithmeticFusedOccurrenceCopyTreeLive.good Q p n t l)).
Local Opaque iterate.

(** All six witness codes occur in reads in the fixed destination. *)
Definition result K n a t out := let M:=up_parameters 6 K in block 6 (normal_bound K)
 (And (read M (up 6 n) (up 6 a) (Var 5) (Var 4))
  (And (read M (up 6 n) (up 6 out) (Var 3) (Var 2))
       (row M (up 6 n) Zero (Var 4) (up 6 t) (Var 1) (Var 0) (Var 2)))).
Lemma result_ren K n a t out f : rename_formula f (result K n a t out) =
 result (rm f K) (rn f n) (rn f a) (rn f t) (rn f out).
Proof.
 unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn [rename_formula];
 rewrite !ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBinderRows.row_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Local Lemma pack G K n a t out h z c y x script
 (left:derives G (read K n a h z)) (right:derives G (read K n out c y)) (body:derives G (row K n Zero z t x script y)) :
 derives G (result K n a t out).
Proof.
 pose (field0 := ArithmeticSourceSubstitutionReadbackPrice.read_field).
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses G 6 _ _ (fun i=>nth i [script;x;y;c;z;h] Zero)).
 - intros [|[|[|[|[|[|i]]]]]] sz;try lia;first [exact (field0 _ _ _ _ _ _ 2 (and_right _ _ _ body))|
    exact (field0 _ _ _ _ _ _ 1 (and_right _ _ _ body))|exact (field0 _ _ _ _ _ _ 2 left)|exact (field0 _ _ _ _ _ _ 3 left)|
    exact (field0 _ _ _ _ _ _ 2 right)|exact (field0 _ _ _ _ _ _ 3 right)].
 - cbn [subst_formula];rewrite !ArithmeticTypedSourcePackets.read_subst,ArithmeticDevelopedPhysicalOperandPredecessor.row_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up.
   exact (and_intro _ _ _ left (and_intro _ _ _ right body)).
Qed.
Lemma open_result G K n a t out goal (got:derives G (result K n a t out))
 (use:forall J f h z c y x script, mv G J f -> derives J (read (rm f K) (rn f n) (rn f a) h z) ->
   derives J (read (rm f K) (rn f n) (rn f out) c y) ->
   derives J (row (rm f K) (rn f n) Zero z (rn f t) x script y) -> derives J (rename_formula f goal)) : derives G goal.
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 6);[|exact got];unfold ArithmeticQuantifierBlocks.raise.
 eapply (use _ (fun i=>6+i) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|
   eapply and_left;apply here|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Qed.
Local Lemma paired G I K n a t out h z c y price
 (inc:derives G (included I K)) (arg:derives G (read I n a h z)) (done0:derives G (read I n out c y))
 (bought:derives G (ArithmeticFusedCalleeReceipt.priced K price n z t y)) : derives G (result K n a t out).
Proof.
 pose (left:=ArithmeticTypedSourceTransfer.auxiliary G I K ArithmeticNormalizedProgram.ReadN [n;a;h;z] inc arg : derives G (read K n a h z)).
 pose (right:=ArithmeticTypedSourceTransfer.auxiliary G I K ArithmeticNormalizedProgram.ReadN [n;out;c;y] inc done0 : derives G (read K n out c y)).
 eapply (ArithmeticFusedCalleeReceipt.open_pair _ _ _ _ _ _ _ _ bought);intros J f x script more _ _ body.
 rewrite result_ren;eapply (pack J (rm f K) (rn f n) (rn f a) (rn f t) (rn f out) (rn f h) (rn f z) (rn f c) (rn f y) x script);
 [lift more left ArithmeticTypedSourcePackets.read_rename|lift more right ArithmeticTypedSourcePackets.read_rename|exact body].
Qed.

(** A real sweep can be read from an unrelated pass table. Its output
    still fits the next source digit. *)
Lemma sweep_size G W pass q n t y B (tables:derives G (ready W pass))
 (machine:derives G (ArithmeticParallelPassObservation.frame q)) (bound:derives G (Le B W))
 (size:derives G (Le (Add n t) B)) (scope0:scoped G n t) (edge:derives G (obs q n t y)) :
 derives G (Le (Add n y) (iterate 26 B)).
Proof.
 destruct scope0 as [U [R [model0 sc]]].
 pose (P:=ArithmeticTypedSourceParallelDigitSyntax.Config W (pass 2) n Zero Zero Zero Zero Zero Zero Zero Zero Zero).
 pose (scope1:=ArithmeticParallelPassExistence.scoped G U R W pass n t model0 tables (transitive _ _ _ _ size bound) sc).
 eapply or_elim;[exact edge| |].
 - eapply transitive;[eapply left_equality;[apply addition_right;eapply and_right;apply here|apply under;exact size]|apply increasing].
 - eapply and_left;eapply (ArithmeticTypedSourceParallelDigitStep.edge _ P pass q B t y eq_refl);
   first [apply under;exact tables|apply under;exact machine|apply under;exact bound|apply here|
          apply and_intro;[apply under;exact size|apply under;exact scope1]].
Qed.
Local Lemma at_model G I M K v n a t out W T
 (mi:derives G (conditions I)) (mm:derives G (conditions M)) (mk:derives G (conditions K))
 (fund:derives G (budget v I)) (cost:derives G (bounds I (iterate 1106 v))) (cash:derives G (radius v K))
 (depth:derives G (Le (Succ n) (dst v))) (size:derives G (Le t (dst v))) (normal:derives G (nf M (Succ n) t))
 (left:derives G (ArithmeticFusedSelectedFiringSource.normalizes I n a))
 (right:derives G (ArithmeticFusedSelectedFiringSource.normalizes I n out))
 (mw:derives G (model W T (Succ W))) (copy:derives G (fact T (Succ W) Substitute [Zero;a;t;out])) :
 derives G (result K n a t out).
Proof.
 assert (inc:derives G (included I K)).
 { pose (paid0:=height_monotone 1106 3413 ltac:(apply Nat.leb_le;vm_compute;reflexivity) G v).
   apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mi|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mk|]].
   apply and_intro;eapply transitive;[exact (and_left _ _ _ cost)|eapply transitive;[exact paid0|exact (and_left _ _ _ cash)]|
     exact (and_right _ _ _ cost)|eapply transitive;[exact paid0|exact (and_right _ _ _ cash)]]. }
 eapply (ArithmeticFusedSelectedFiringSource.use _ _ _ _ _ left);intros J f h z more operand.
 pose proof (more _ right) as rhs;rewrite ArithmeticFusedSelectedFiringSource.normalizes_ren in rhs.
 eapply (ArithmeticFusedSelectedFiringSource.use _ _ _ _ _ rhs);intros H g c y next final.
 rewrite ArithmeticDomainSyntax.rename_formula_comp,result_ren.
 pose (fg:=fun k=>g(f k));pose (both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next).
 pose proof (next _ operand) as arg;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in arg.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in final.
 pose proof (both _ size) as tb;pose proof (both _ depth) as nb;cbn [rename_formula rename_term] in tb,nb;unfold dst in tb,nb;rewrite iterate_rename in tb,nb.
 pose proof (both _ cost) as bounds1;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in bounds1.
 eapply (paired H (rm fg I) (rm fg K) (rn fg n) (rn fg a) (rn fg t) (rn fg out) (rn g h) (rn g z) c y (iterate 3054 (rn fg v))
    ltac:(lift both inc ArithmeticTypedSourceTransfer.includes_rename) arg final).
 exact (ArithmeticDevelopedOperandClock.price_at H (rm fg I) (rm fg M) (rm fg K) (rn fg v) (rn fg n) (rn fg a) (rn g z) (rn g h)
       (rn fg t) (rn fg out) c y (rn fg W) (rn fg T)
       ltac:(lift both mi conditions_rename) ltac:(lift both mm conditions_rename) ltac:(lift both mk conditions_rename)
       ltac:(lift both fund ArithmeticDevelopedCompactPackage.funded_ren) bounds1 ltac:(lift both cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
       nb tb ltac:(lift both normal ArithmeticHereditaryNormalSyntax.normal_rename) arg final
       ltac:(lift both mw model_rename) ltac:(lift both copy fact_rename)).
Qed.

Theorem at_receipts G M K Q P e mid len v pass p q d n a t out am ag af om og ofl W T
 (window:paid G e mid len v) (time:derives G (Le d len)) (tables:derives G (ready (dst v) pass))
 (past:derives G (ArithmeticDevelopedHistoryClock.line (clocked Q P) p (run (dst v)) (pass 4) d))
 (arg:derives G (receipt Q p q d n a am ag af)) (done0:derives G (receipt Q p q d n out om og ofl))
 (arg_fits:derives G (Le (Add n a) (start mid))) (out_fits:derives G (Le (Add n out) (start mid)))
 (depth:derives G (Le (Succ n) (dst v))) (size:derives G (Le t (dst v)))
 (mm:derives G (conditions M)) (normal:derives G (nf M (Succ n) t))
 (mk:derives G (conditions K)) (cash:derives G (radius v K))
 (mw:derives G (model W T (Succ W))) (copy:derives G (fact T (Succ W) Substitute [Zero;a;t;out])) :
 derives G (result K n a t out).
Proof.
 eapply (ArithmeticDevelopedCompactPackage.allocate G v);intros J f I more mi small fund;rewrite result_ren.
 pose (w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window).
 pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite iterate_rename in tb.
 pose proof (more _ past) as clock;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in clock;unfold dst in clock;rewrite iterate_rename in clock.
 pose proof (more _ depth) as nn;pose proof (more _ size) as tt0;cbn [rename_formula rename_term] in nn,tt0;unfold dst in nn,tt0;rewrite iterate_rename in nn,tt0.
 eapply (at_model J I (rm f M) (rm f K) (rn f v) (rn f n) (rn f a) (rn f t) (rn f out) (rn f W) (rn f T)
   mi ltac:(lift more mm conditions_rename) ltac:(lift more mk conditions_rename) fund small ltac:(lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
   nn tt0 ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename) _ _ ltac:(lift more mw model_rename) ltac:(lift more copy fact_rename)).
 Unshelve.
 all: match goal with
 | |- derives _ (ArithmeticFusedSelectedFiringSource.normalizes _ _ (rn _ ?x)) =>
   let b:=fresh in let fit:=fresh in
   first [unify x a;pose proof (more _ arg) as b;pose proof (more _ arg_fits) as fit|
          pose proof (more _ done0) as b;pose proof (more _ out_fits) as fit];
   cbn [rename_formula rename_term] in b,fit;rewrite ArithmeticDevelopedBookedChart.booked_ren,ArithmeticFusedOccurrenceCopyTreeLive.good_ren in b;
   unfold start in fit;rewrite iterate_rename in fit;
   let book:=constr:(and_left _ _ _ b) in
   let stamp:=constr:(and_right _ _ _ (and_right _ _ _ book)) in
   let mods:=constr:(and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ book)))) in
   eapply ArithmeticDevelopedOperandClock.booked_read;[exact w1|exact tb|exact (more _ time)|
     exists (rr f p 1),(rr f p 3);exact (and_left _ _ _ mods,and_left _ _ _ stamp)|exact fit|exact book|exact (and_right _ _ _ b)|exact clock|exact mi|exact fund]
 end.
Qed.
Local Abbreviation app := (binary TApp). Local Abbreviation lam := (binary TLam).
Local Abbreviation base := ArithmeticUniformSweepInduction.fixed. Local Abbreviation machine := ArithmeticUniformSweepInduction.pass.
Local Abbreviation op := ArithmeticRankedRedexProgram.Application. Local Abbreviation tag := ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation grid := ArithmeticLiftedPassStorage.fields. Local Abbreviation valid := ArithmeticLiftedPassAgreementEffects.valid.
Local Abbreviation parts b v := (ArithmeticLiftedPassCases.observations b ArithmeticLiftedPassProgram.Beta v).
Local Abbreviation ends := ArithmeticDevelopedEnclosingCallerChildren.endpoints.
Local Abbreviation location := ArithmeticSourceLocations.location.
Local Definition next (mid:location) := ArithmeticDevelopedClassifierWindow.child mid (ArithmeticSourceLocations.seed mid)
 (ArithmeticSourceLocations.raw mid) (ArithmeticSourceLocations.normal mid) (ArithmeticSourceLocations.worker mid) (ArithmeticSourceLocations.entry mid).

Local Lemma body_normal G X Z M n D ann t T l (ready0:derives G (ArithmeticSelectedStampLeaves.ready X))
 (typed:derives G (ArithmeticDevelopedRegisteredOperator.operator X Z n D (lam ann t) T l))
 (mm:derives G (conditions M)) (price:derives G (ArithmeticDevelopedSignedNormal.price M (Succ n) t)) :
 derives G (nf M (Succ n) t).
Proof.
 eapply (ArithmeticFusedSelectedTypedMarkView.invert G X Z n D (lam ann t) T l _ (and_left _ _ _ typed) (and_right _ _ _ typed)).
 intros J f rule s more dep env term0 ty0 lab hdr kids;rewrite ArithmeticBinaryConstructors.binary_rename in term0.
 destruct rule as [[]|[]|];try solve[apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact term0];discriminate].
 pose (body:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ term0).
 pose (obs0:=ArithmeticSelectedStampWitness.obs (ArithmeticSelectedStampWitness.ren f X)).
 pose (access:=ltac:(lift more ready0 ArithmeticSelectedStampLeaves.ready_ren) : derives J (ArithmeticSelectedStampLeaves.ready (ArithmeticSelectedStampWitness.ren f X))).
 rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
 eapply (ArithmeticDevelopedSignedNormal.from_stamp J (rm f M) (syntax_bound obs0) (syntax_table obs0) (ArithmeticRankStampWitness.carrier obs0)
    (ArithmeticSelectedStampWitness.ranks (ArithmeticSelectedStampWitness.ren f X)) (Succ (rn f n)) (rn f t) (s 8) (s 10) (s 11)).
 - apply ArithmeticTypedSourceTransfer.joint;lift more mm conditions_rename.
 - exact (original_model _ _ (and_left _ _ _ access)).
 - exact (and_left _ _ _ (and_right _ _ _ access)).
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hdr)))];
   repeat first [split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption|apply successor;assumption|apply successor;apply symmetry;assumption].
 - lift more price ArithmeticDevelopedSignedNormal.price_ren.
Qed.

(** Price the current operator directly from its original registered track. *)
Lemma registered_size G X Z P w I U D V C oh th mid p n addr t l init il W g h physical mark
 (a:=ArithmeticDevelopedPhysicalQueryMotive.address n addr)(M:=ArithmeticSelectedStampWitness.obs X)
 (auth:derives G (ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V C oh th))
 (level:derives G (Eq n (w 3))) (cut:derives G (Le (w 4) n))
 (fits:derives G (Le (normal_bound M) (iterate 11 (ArithmeticProjectedSweepWindow.source mid))))
 (node:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z P w a t l init il W g h))
 (trail:ArithmeticDevelopedRegisteredChildren.track G p (a 4) init il n physical mark):
 derives G (Le (Add n physical) (start mid)).
Proof.
 pose (operation:=ArithmeticDevelopedRegisteredSweepRead.substitution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ auth level node trail).
 pose (stock:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose (operand:=and_left _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ auth)).
 assert (rep:derives G (ArithmeticTypedEnvironmentSyntax.typing M n D (w 5) V)).
 { eapply ArithmeticFactTransport.transport;[|exact operand];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact level]. }
 pose (depth:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 rep) fits).
 eapply (ArithmeticDevelopedRegisteredSweepRead.typed_raw G M (iterate 11 (ArithmeticProjectedSweepWindow.source mid)) n (w 4) D (a 1) (w 5) V t W physical
    ((ArithmeticFusedSelectedQuerySource.box w)0) ((ArithmeticFusedSelectedQuerySource.box w)1) _
    (and_left _ _ _ (and_right _ _ _ auth)) rep (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ node))) cut fits
    (and_left _ _ _ (ArithmeticDevelopedRegisteredOperandCopy.copies stock)) operation).
 intros J f more raw;cbn [rename_formula rename_term];unfold start;rewrite iterate_rename.
 pose proof (more _ depth) as nn;cbn [rename_formula] in nn;rewrite iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in raw,nn.
 eapply transitive;[eapply sum_bound;[eapply transitive;[exact nn|apply increasing]|exact (ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ raw)]|].
 unfold ArithmeticProjectedSweepWindow.source;rewrite <-!iterate_add;apply height_monotone;lia.
Qed.

Section Earlier.
Context {G Q P} {e : nat -> term} {old : bool} {s r v b tape : nat -> term} {mid rem peak pass K}
 (p:=base e)(q:=machine e)(d:=e 4)(n:=v 0)(out:=lam (r 2) (r 3))
 (aligned:ArithmeticUniformSweep.aligned e)
 (outer:ArithmeticUniformSweepSite.site G (clocked Q P) p q d (op old) s (r 9))
 (edges:derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
 (kids:derives G (ArithmeticUniformSweepProvenance.call (clocked Q P) p d old s r))
 (prior:derives G (ArithmeticDevelopedSweepPredecessor.prefix (clocked Q P) e (app (s 2) (s 3))))
 (dep:derives G (Eq n (s 1))) (place:derives G (Eq (app (v 1) (v 2)) (s 2)))
 (lab:derives G (Eq (tag (v 5) (v 3) (v 4)) (s 4))) (returned:derives G (Eq (v 12) out))
 (own:derives G (valid (grid p))) (other:derives G (valid b)) (step:derives G (parts b v)) (children:derives G (ends p q v))
 (window:paid G tape mid (Succ rem) peak) (time:derives G (Le d rem)) (tables:derives G (ready (dst peak) pass))
 (past:derives G (ArithmeticDevelopedHistoryClock.line (clocked Q P) p (run (dst peak)) (pass 4) d))
 (mk:derives G (conditions K)) (cash:derives G (radius peak K)).
Local Lemma window1 : paid G tape (next mid) rem peak.
Proof.
 apply ArithmeticDevelopedClassifierWindow.predecessor;[exact window|].
 eapply transitive;[exact (ArithmeticProjectedSweepWindow.source_bound _ _ _ _ _ window)|apply increasing].
Qed.
Local Lemma geometry (initial:derives G (Le (Add (s 1) (s 2)) (start mid))) :
 (derives G (Le (Add n (v 8)) (start (next mid))) * derives G (Le (Add n out) (start (next mid))) *
  derives G (Le (Succ n) (dst peak)) * derives G (Le (v 11) (dst peak)))%type.
Proof.
 pose (sup:=ArithmeticUniformSweepSite.supplied0 outer). pose (frame:=and_left _ _ _ (and_right _ _ _ sup)).
 pose (syntax0:=and_left _ _ _ (and_left _ _ _ sup)).
 pose (scope0:=and_left _ _ _ (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode (p 1) (p 3) (s 1) (s 2) (s 3)
    syntax0 (ArithmeticUniformSweepSite.source_scoped outer))).
 assert (inner:derives G (ArithmeticUniformSweepInduction.scope p n (app (v 1) (v 2)))).
 { eapply ArithmeticFactTransport.transport;[|exact scope0];repeat first [split|exact tt|apply symmetry;assumption|apply eq_reflexivity]. }
 pose (sub:=ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode (p 1) (p 3) n (v 1) (v 2) syntax0 inner).
 pose (old_bound:=left_equality _ _ _ _ (symmetry _ _ _ (addition _ _ _ _ _ dep place)) initial).
 pose (over:=ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ window).
 pose (bound1:=ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ window1).
 assert (child:forall x y,derives G (Le (Succ x) (app (v 1) (v 2))) ->
     derives G (ArithmeticUniformSweepInduction.scope p n x) -> derives G (obs q n x y) ->
     derives G (Le (Add n y) (start (next mid)))).
 { intros x y less sc real;apply (sweep_size G (dst peak) pass q n x y (start mid) tables frame over).
   - eapply transitive;[eapply ArithmeticAdditionOrder.right_monotone;apply ArithmeticCallBounds.forget_successor;exact less|exact old_bound].
   - exists (p 1),(p 3);exact (syntax0,sc).
   - exact real. }
 pose (aa:=child _ _ (ArithmeticBinaryConstructors.second_bound _ _ _ _) (and_right _ _ _ sub) (and_left _ _ _ (and_right _ _ _ children))).
 pose (ff:=child _ _ (ArithmeticBinaryConstructors.first_bound _ _ _ _) (and_left _ _ _ sub) (and_left _ _ _ children)).
 assert (end0:derives G (Le (Add n out) (start (next mid)))).
 { eapply left_equality;[apply addition_left;apply symmetry;exact dep|].
   eapply (sweep_size G (dst peak) pass q (s 1) (s 2) out (start mid) tables frame over initial).
   - exists (p 1),(p 3);exact (syntax0,scope0).
   - exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edges))). }
 split;[split;[exact (aa,end0)|]|].
 - eapply transitive;[apply ArithmeticExponentLaws.lower|].
   eapply transitive;[apply (ArithmeticTermTowerBounds.monotone 1);eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact old_bound]|].
   eapply transitive;[apply (height_monotone 1 26);lia|exact bound1].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|].
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact ff|exact bound1]].
Qed.
Theorem at_site X Z D T
 (ready0:derives G (ArithmeticSelectedStampLeaves.ready X))
 (marked:derives G (ArithmeticDevelopedRegisteredOperator.operator X Z n D (v 1) T (v 3)))
 (initial:derives G (Le (Add (s 1) (s 2)) (start mid))) :
 derives G (result K n (v 8) (v 11) out).
Proof.
 destruct (geometry initial) as [[[arg_fits out_fits]depth]size].
 pose (fn:=ArithmeticDevelopedSignedMarkedPass.at_operator G X Z b n D (v 1) T (v 3) (lam (v 7) (v 11))
    (ArithmeticRankedRedexProgram.binder_stamp (v 14) (v 15) (v 16) (v 17)) (and_left _ _ _ ready0) (and_left _ _ _ other) marked (and_left _ _ _ step)).
 assert (fund:derives G (ArithmeticDevelopedComponentChecker.price K (dst peak))).
 { unfold ArithmeticDevelopedComponentChecker.price,dst;rewrite <-iterate_add.
   apply and_intro;eapply transitive;[apply (height_monotone _ 3413);lia|exact (and_left _ _ _ cash)|
    apply (height_monotone _ 3413);lia|exact (and_right _ _ _ cash)]. }
 pose (normal:=body_normal G X Z K n D (v 7) (v 11) T _ ready0 fn mk (ArithmeticDevelopedBodyBudget.at_body G K (dst peak) n (v 11)
    (transitive _ _ _ _ (successor_right _ _ _ (reflexive G n)) depth) size fund)).
 assert (copy:derives G (fact (b 2) (Succ (b 3)) Substitute [Zero;v 8;v 11;out])).
 { eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ step)))];
   repeat first [split|exact tt|apply eq_reflexivity|exact returned]. }
 eapply (ArithmeticDevelopedEarlierOperand.at_pair G Q P e old s r v b _ aligned outer edges kids prior dep place lab
   (and_left _ _ _ (and_right _ _ _ children)) own other (and_left _ _ _ (and_right _ _ _ step))).
 intros J f g flag more arg done0;rewrite result_ren.
 pose proof (more _ tables) as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite iterate_rename in tb.
 pose proof (more _ past) as clock;rewrite ArithmeticDevelopedHistoryClock.line_ren,ArithmeticParallelPassBounds.runs_rename in clock;unfold dst in clock;rewrite iterate_rename in clock.
 pose proof (more _ depth) as nn;pose proof (more _ size) as tt0;cbn [rename_formula rename_term] in nn,tt0;unfold dst in nn,tt0;rewrite iterate_rename in nn,tt0.
 pose proof (more _ out_fits) as out1;pose proof (more _ arg_fits) as arg1;cbn [rename_formula rename_term] in arg1,out1;unfold start in arg1,out1;rewrite iterate_rename in arg1,out1.
 exact (at_receipts J (rm f K) (rm f K) Q P _ (ArithmeticSourceLocations.moved f (next mid)) (rn f rem) (rn f peak) (ArithmeticParallelPassBounds.acted f pass)
  (rr f p) (rr f q) (rn f d) (rn f n) (rn f (v 8)) (rn f (v 11)) (rn f out) (rn f (v 10)) g flag (rn f (r 4)) (rn f (s 6)) (rn f (r 5)) (rn f (b 3)) (rn f (b 2))
  (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more window1) (more _ time) tb clock arg
  ltac:(unfold out;rewrite ArithmeticBinaryConstructors.binary_rename;exact done0)
  arg1 out1 nn tt0 ltac:(lift more mk conditions_rename) ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename) ltac:(lift more mk conditions_rename)
  ltac:(lift more cash ArithmeticFusedPathDeclarationSquarePrice.radius_ren) ltac:(lift more (and_left _ _ _ (and_right _ _ _ other)) model_rename) ltac:(lift more copy fact_rename)).
Qed.
(** At a hit of the original function, both the signed operator and the
    initial physical size follow from the caller's two registered tracks. *)
Theorem at_registered X Z F w I U D T C oh th addr fn x W l tree mark0 g h lf f0 fm B gf hf O N H E
 (address:=ArithmeticDevelopedPhysicalQueryMotive.address (s 1) addr)
 (M:=ArithmeticSourceLocations.at_model mid)
 (cfg:derives G (ArithmeticSelectedStampLeaves.ready X))
 (auth:derives G (ArithmeticDevelopedSourcePolicy.facts X Z F w I U D T C oh th))
 (size:derives G (bounds M (ArithmeticProjectedSweepWindow.source mid)))
 (instance:ArithmeticSelectedStampWitness.obs X = ArithmeticTypedModelSyntax.instance (ArithmeticDevelopedClassifierTables.bill M) O N H E)
 (level:derives G (Eq (s 1) (w 3))) (cut:derives G (Le (w 4) (s 1)))
 (application:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z F w address (app fn x) l tree mark0 W g h))
 (app_track:ArithmeticDevelopedRegisteredChildren.track G p (address 4) tree mark0 (s 1) (s 2) (s 4))
 (operator0:derives G (ArithmeticDevelopedRegisteredChildren.entry X Z F w address fn lf f0 fm B gf hf))
 (fn_track:ArithmeticDevelopedRegisteredChildren.track G p (address 4) f0 fm n (v 1) (v 3))
 (hit:derives G (ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedSelectedQuerySource.box w) (address 3) fn)) :
 derives G (result K n (v 8) (v 11) out).
Proof.
 eapply (at_site X Z D T cfg).
 - exact (ArithmeticDevelopedEnclosingBodyQuery.at_registered_input G X Z F w I U D T C oh th address p v fn lf f0 fm B gf hf
    auth operator0 fn_track hit (transitivity _ _ _ _ dep level)).
 - eapply registered_size;[exact auth|exact level|exact cut| |exact application|exact app_track].
   rewrite instance;exact (ArithmeticDevelopedClassifierCost.normal_bound G M _ (and_left _ _ _ size) (and_right _ _ _ size)).
Qed.
End Earlier.
End ArithmeticDevelopedEarlierCalleeRead.
Print Assumptions ArithmeticDevelopedEarlierCalleeRead.open_result.
Print Assumptions ArithmeticDevelopedEarlierCalleeRead.sweep_size.
Print Assumptions ArithmeticDevelopedEarlierCalleeRead.at_receipts.
Print Assumptions ArithmeticDevelopedEarlierCalleeRead.registered_size.
Print Assumptions ArithmeticDevelopedEarlierCalleeRead.at_site.
Print Assumptions ArithmeticDevelopedEarlierCalleeRead.at_registered.
