(** Both reads of a copied redex at their physical deadlines. The original
    frame aligns the callee price, and the smaller classifier clock is
    requested only with the strict decrease from that frame. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticSourceLocations ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCapturedBinderRows
 ArithmeticTypedSourceTransfer ArithmeticOffsetSubstitutionSetup ArithmeticRankedOccurrenceInduction
 ArithmeticUniformSweepSite ArithmeticUniformSweepWitness ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticLiftedPassInvariant ArithmeticRankedRedexProgram
 ArithmeticTypedSourceParallelContractum ArithmeticProjectedRawInput ArithmeticProjectedSweepWindow ArithmeticParallelPassBounds
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourcePackets
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation
 ArithmeticDevelopedCompactPackage ArithmeticDevelopedHistoryClock ArithmeticDevelopedReadTreeBookedRows
 ArithmeticDevelopedProjectedHistory ArithmeticDevelopedDomainGradeClock ArithmeticDevelopedDomainGradeCases ArithmeticDevelopedPhysicalOperandJoint
 ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticDevelopedQueryInclusion ArithmeticFusedSelectedOperandLookup
 ArithmeticDevelopedTerminalRow ArithmeticDevelopedTerminalRead ArithmeticDevelopedClassifierRow ArithmeticDevelopedClassifierOne ArithmeticDiscreteOrder ArithmeticPrefixRules
 ArithmeticInductionSyntax ArithmeticSuccessorDeductions ArithmeticDevelopedOperandClock ArithmeticDevelopedClassifierOccurrence
 ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticScopeViews ArithmeticRankStampNodes ArithmeticDevelopedClassifierSource ArithmeticDevelopedClassifierWindow
 ArithmeticDevelopedClassifierDescent ArithmeticDevelopedClassifierTables ArithmeticDevelopedClassifierStages ArithmeticTypedModelSyntax ArithmeticBinaryConstructors ArithmeticFusedZeroHead
 ArithmeticUniformSweepProvenance EAProofTactics ArithmeticFusedPathDeclarationNestedLambda ArithmeticSelectedLambdaComparison ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer.

Module ArithmeticDevelopedPaidCopyClock.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation observed:=ArithmeticDevelopedPhysicalOperandPredecessor.observed.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation raw:=ArithmeticProjectedRawInput.value.
Local Abbreviation ctrl:=ArithmeticTypedSourceParallelContractum.shared. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation app:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation cap:=ArithmeticUniformSweepSite.cap. Local Abbreviation hist:=ArithmeticDevelopedHistoryClock.line.
Local Abbreviation seed:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation included:=ArithmeticDevelopedQueryInclusion.included.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation pi:=(binary TPi).
Local Abbreviation it:=iterate. Local Opaque iterate.
Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.

Local Abbreviation parent_clock s := (s 0).
Local Abbreviation callee_grade s := (s 6).
Local Abbreviation callee_mark r := (r 4).

Theorem at_copy G K R P e mid len peak pass p d old s r mark flag (n:=s 1)(q:=ctrl(dst peak)pass)
 (call:site G(clocked R P)p q d(app old)s(r 9))
 (post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (edge:derives G(ArithmeticUniformSweepWitness.transition(clocked R P)p n(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (window:ArithmeticProjectedSweepWindow.paid G e mid len peak)(tables:derives G(ArithmeticParallelPassBounds.ready(dst peak)pass))
 (deadline:derives G(Le d len))(depth:derives G(Le n(src mid)))(value:raw G(src mid)n Zero(r 6)(r 3)(r 9))
 (previous:derives G(hist(clocked R P)p(ArithmeticParallelPassBounds.runs(dst peak))(pass 4)d))
 (mk:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded peak K)):
 derives G(observed K n(r 6)(r 3)(r 9)).
Proof.
 pose(supply:=ArithmeticUniformSweepSite.supplied0 call).
 pose(enabled:=ArithmeticUniformSweepSite.enabled call).
 pose(scope:=ArithmeticUniformSweepSite.destination G p q d _ _ _ supply(ArithmeticUniformSweepSite.source_scoped call)(ArithmeticUniformSweepSite.real call)).
 pose(book:=ArithmeticDevelopedPhysicalOperandJoint.post_chart G R P p q d n(phys s)(tag s)(s 10)Zero(r 9)mark flag supply enabled
   (ArithmeticLiftedPassInvariant.graphs _ _ _ _ enabled)scope(and_intro _ _ _ post edge)).
 apply (ArithmeticDevelopedTerminalRead.read G K e mid len peak pass n (r 6) (r 3) (r 9) d window tables depth value mk fund).
 exact (ArithmeticDevelopedTerminalRead.from_chart G K R P p q e mid len peak pass n (r 9) d mark (s 10) flag
   window tables deadline (ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ value)
   (ArithmeticDevelopedProjectedHistory.raw_bound _ _ _ _ _ _ _ depth value)
   (and_left _ _ _ book) (and_right _ _ _ book) previous mk fund).
Qed.

Definition invariant A p M K B T V Q len :=
 Imp (Le (Var 0) (shift_term len))
 (And (ArithmeticDevelopedHistoryClock.property A p (ArithmeticParallelPassBounds.runs V) Q)
      (ArithmeticDevelopedClassifierRow.property M K B T V Q)).

Lemma invariant_bounded A p M K B T V Q len : bounded (invariant A p M K B T V Q len).
Proof. apply bounded_imp;[constructor|apply bounded_and;[apply ArithmeticDevelopedHistoryClock.line_bounded|
 apply ArithmeticDevelopedClassifierRow.line_bounded]]. Qed.

Lemma prior_at G A p M K B T V Q len parent child
 (prior : derives G (ArithmeticInductionSyntax.before (invariant A p M K B T V Q len) parent))
 (decrease : derives G (Le (Succ child) parent)) (paid : derives G (Le child len)) :
 derives G (And (hist A p (ArithmeticParallelPassBounds.runs V) Q child)
                (ArithmeticDevelopedClassifierRow.line M K B T V Q child)).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ parent child prior decrease) as prev.
 change (derives G (Imp (Le child (subst_term (replace_zero child) (shift_term len)))
  (And (inst child (ArithmeticDevelopedHistoryClock.property A p (ArithmeticParallelPassBounds.runs V) Q))
       (inst child (ArithmeticDevelopedClassifierRow.property M K B T V Q))))) in prev.
 rewrite instantiate_shift_term,ArithmeticDevelopedHistoryClock.inst_line,ArithmeticDevelopedClassifierRow.prop_inst in prev.
 exact (imp_elim _ _ _ prev paid).
Qed.

(** Both firing rules share the same physical site, typed operand and paid
    window. Only the argument classification and its smaller clock differ. *)
Section CopiedBeta.
Context (G : list formula) (K B : parameters)
  (X : ArithmeticSelectedStampWitness.settings) (Z : term)
  (R P R1 : ArithmeticRankedOccurrenceInduction.motive) (inside : included seed R1)
  (e : nat -> term) (mid : ArithmeticSourceLocations.location) (len peak : term)
  (pass p : nat -> term) (d : term) (old : bool) (s r : nat -> term)
  (F : ArithmeticOffsetSubstitutionSetup.parameters)
  (v b D C z h ca i cb j L body rawBody rawType W T mark flag : term).

Let M := obs X.
Let A := r 2.
Let n := s 1.
Let q := ctrl (dst peak) pass.

Context
 (call:site G(clocked R P)p q d(app old)s(r 9))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (aligned:derives G(ArithmeticUniformSweepBetaSource.align s r))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (edge:derives G(ArithmeticUniformSweepWitness.transition(clocked R P)p n(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (previous:derives G(hist(clocked R P)p(ArithmeticParallelPassBounds.runs(dst peak))(pass 4)d)).
Variable literal_clock : derives G(Le(Succ i)(callee_grade s))->derives G(Le i d)->ArithmeticDevelopedDomainGradeClock.clocks G R1 peak pass n rawType i.
Variable argument_clock : derives G(Le(Succ i)(callee_grade s))->derives G(Le i d)->ArithmeticDevelopedDomainGradeCases.when_lambda G R1 peak pass n z rawType i.

Context
 (chart:derives G(ArithmeticFusedSelectedTypedMarkTable.model X Z))
 (node:derives G(ArithmeticFusedSelectedTypedMark.row X Z n D(binary TLam A(r 3))(pi A C)(callee_mark r)))
 (window:ArithmeticProjectedSweepWindow.paid G e mid len peak)(tables:derives G(ArithmeticParallelPassBounds.ready(dst peak)pass))
 (deadline:derives G(Le d len))(nn:derives G(Le n(src mid)))
 (physical:raw G(src mid)n Zero(r 6)(r 3)(r 9))(cod:raw G(src mid)n Zero z C rawType)
 (model0:derives G(model W T(Succ W)))(copy:derives G(fact T(Succ W)Substitute[Zero;z;r 3;rawBody]))
 (mb:derives G(conditions B))(mm:derives G(conditions M))(mk:derives G(conditions K))
 (body_fund:derives G(ArithmeticDevelopedCompactPackage.funded peak B))(cod_fund:derives G(ArithmeticDevelopedCompactPackage.funded peak K))
 (room:derives G(ArithmeticFusedPathDeclarationSquarePrice.radius v K))
 (small:derives G(ArithmeticFusedPathDeclarationSquarePrice.bounds M(it 1150 v)))(limit:derives G(Le(normal_bound B)(it 2352 v)))
 (syn:derives G(Le(ArithmeticPolynomialWorkerScope.capacity b)(syntax_bound M)))(aux:derives G(Le(ArithmeticFusedDomainQuotation.capacity b)(normal_bound M)))
 (nb:derives G(Le(Succ n)b))(tb:derives G(Le(r 3)b))
 (formed0:derives G(formed M n D A(r 3)C ca i cb j))(operand:derives G(read M n(r 6)h z))(endpoint:derives G(typed M n D z A)).
Context (literal : derives G (Eq z (binary TLam L body)))
        (scope : ArithmeticProjectedRawInput.scoped G n z).

Local Abbreviation paired_reads :=
  (derives G (And (Le (Succ d) (parent_clock s))
             (And (Le (Succ i) (callee_grade s))
             (And (Le i d)
             (And (observed K n z (r 3) rawBody) (observed K n z C rawType)))))).

Local Lemma pair_reads
  (body_read : derives G (observed B n (r 6) (r 3) (r 9)))
  (classifier_read : derives G (Le (Succ i) (callee_grade s)) -> derives G (Le i d) ->
                     derives G (observed K n z C rawType)) : paired_reads.
Proof.
 eapply(ArithmeticDevelopedPhysicalOperandJoint.joint_from G K B X Z p d old s r F v b D C z h ca i cb j rawBody rawType W T
   (cap call)frame aligned chart node model0 copy mb mm mk room small limit syn aux nb tb formed0 operand).
 - exact body_read.
 - exact classifier_read.
Qed.

Local Lemma finish_copy
  (classifier_read : derives G (Le (Succ i) (callee_grade s)) -> derives G (Le i d) ->
                     derives G (observed K n z C rawType)) : paired_reads.
Proof.
 apply pair_reads; [|exact classifier_read].
 exact(at_copy G B R P e mid len peak pass p d old s r mark flag call post edge window tables deadline nn physical previous mb body_fund).
Qed.

Theorem at_terminal
  (body_row : derives G (ArithmeticDevelopedTerminalRow.terminal B (dst peak) (pass 4) n (r 9) d))
  (classifier_row : derives G (Le (Succ i) (callee_grade s)) -> derives G (Le i d) ->
     derives G (ArithmeticDevelopedTerminalRow.terminal K (dst peak) (pass 4) n rawType i)) : paired_reads.
Proof.
 apply pair_reads.
 - exact (ArithmeticDevelopedTerminalRead.read G B e mid len peak pass n (r 6) (r 3) (r 9) d
           window tables nn physical mb body_fund body_row).
 - intros strict fee.
   exact (ArithmeticDevelopedTerminalRead.read G K e mid len peak pass n z C rawType i
           window tables nn cod mk cod_fund (classifier_row strict fee)).
Qed.

Local Lemma at_classifier rawTable
 (storage : derives G (model (it 153 (src mid)) rawTable (Succ (it 153 (src mid)))))
 (line : derives G (ArithmeticDevelopedClassifierRow.line K K (src mid) rawTable (dst peak) (pass 4) i)) :
 derives G (observed K n z C rawType).
Proof.
 apply (ArithmeticDevelopedTerminalRead.read G K e mid len peak pass n z C rawType i window tables nn cod mk cod_fund).
   assert (included : derives G (ArithmeticTypedSourceTransfer.includes M K)).
   { apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mm)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mk)|]].
     pose (price := ArithmeticTermTowerBounds.height_monotone 1150 3413 ltac:(lia) G v).
     apply and_intro;[exact (transitive _ _ _ _ (and_left _ _ _ small) (transitive _ _ _ _ price (and_left _ _ _ room)))|
                      exact (transitive _ _ _ _ (and_right _ _ _ small) (transitive _ _ _ _ price (and_right _ _ _ room)))]. }
   pose (formedK := ArithmeticDevelopedPhysicalOperandJoint.copy_formation _ _ _ _ _ _ _ _ _ _ _ _ included formed0).
   pose (operandK := ArithmeticDevelopedPhysicalOperandJoint.copy_typed _ _ _ _ _ _ _ included endpoint).
   exact (ArithmeticDevelopedClassifierRow.classifier G K K e mid len peak rawTable (pass 4) n D z A (r 3) C ca i cb j rawType
          window mk mk cod_fund storage nn scope cod formedK operandK line).
Qed.

Theorem at_prior rawTable
 (storage : derives G (model (it 153 (src mid)) rawTable (Succ (it 153 (src mid)))))
 (prior : derives G (ArithmeticInductionSyntax.before
   (invariant (clocked R P) p K K (src mid) rawTable (dst peak) (pass 4) len) (parent_clock s))) : paired_reads.
Proof.
 pose (parent := symmetry _ _ _ (cap call)).
 pose (row := prior_at G (clocked R P) p K K (src mid) rawTable (dst peak) (pass 4) len (parent_clock s)).
 apply pair_reads.
 - pose (at_body := row d prior (right_equality _ _ _ _ parent (reflexive G (Succ d))) deadline).
   exact (at_copy G B R P e mid len peak pass p d old s r mark flag call post edge window tables deadline nn
          physical (and_left _ _ _ at_body) mb body_fund).
 - intros strict fee.
   pose (child := row i prior (right_equality _ _ _ _ parent (ArithmeticSuccessorDeductions.successor_monotone _ _ _ fee))
                             (transitive _ _ _ _ fee deadline)).
   exact (at_classifier rawTable storage (and_right _ _ _ child)).
Qed.

(** In a freshly booked chart the history at d comes from that chart's own
    sweep induction. The classifier still uses the original outer prefix
    in K. Both bounds follow from the same physical parent. *)
Theorem at_outer rawTable outer
 (storage : derives G (model (it 153 (src mid)) rawTable (Succ (it 153 (src mid)))))
 (within : derives G (Le (parent_clock s) outer))
 (prior : derives G (ArithmeticInductionSyntax.before
     (Imp (Le (Var 0) (shift_term len)) (ArithmeticDevelopedClassifierRow.property K K (src mid) rawTable (dst peak) (pass 4))) outer)) :
 paired_reads.
Proof.
 apply finish_copy;intros strict fee;apply (at_classifier rawTable storage).
 pose (lt := transitive _ _ _ _ (right_equality _ _ _ _ (symmetry _ _ _ (cap call))
                 (ArithmeticSuccessorDeductions.successor_monotone _ _ _ fee)) within).
 pose proof (ArithmeticPrefixRules.use_row G _ outer i prior lt) as answer.
 change (derives G (Imp (Le i (subst_term (replace_zero i) (shift_term len)))
   (inst i (ArithmeticDevelopedClassifierRow.property K K (src mid) rawTable (dst peak) (pass 4))))) in answer.
 rewrite instantiate_shift_term,ArithmeticDevelopedClassifierRow.prop_inst in answer.
 exact (imp_elim _ _ _ answer (transitive _ _ _ _ fee deadline)).
Qed.

(** With at most two sweeps left on entry, the actual frame pays every
    classifier directly, including a replacement that reduces to a lambda. *)
Theorem within_two (early : derives G (Le (parent_clock s) (Succ (Succ Zero)))) : paired_reads.
Proof.
 apply finish_copy;intros strict fee.
 pose (depth := ArithmeticDiscreteOrder.reflects _ _ _ (left_equality _ _ _ _ (cap call) early)).
 pose (rawTable := ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ cod).
 pose (storage := ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ cod).
 pose (row := ArithmeticDevelopedClassifierOne.low G M K e mid len peak rawTable pass i window
      (transitive _ _ _ _ fee deadline) (transitive _ _ _ _ fee depth) mm mk cod_fund storage tables).
 apply (ArithmeticDevelopedTerminalRead.read G K e mid len peak pass n z C rawType i window tables nn cod mk cod_fund).
 exact (ArithmeticDevelopedClassifierRow.classifier G M K e mid len peak rawTable (pass 4) n D z A (r 3) C ca i cb j rawType
       window mm mk cod_fund storage nn scope cod formed0 endpoint row).
Qed.

Section FreshObserver.
Context (children : derives G (ArithmeticUniformSweepProvenance.call (clocked R P) p d old s r))
        (edges : derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
        (reserve : derives G (ArithmeticFusedPathDeclarationSquarePrice.radius peak K)).

Local Lemma pair_at
 (body_read : derives G (observed K n z (r 3) rawBody))
 (purchase : derives G (Le (Succ i) (callee_grade s)) -> derives G (Le i d) -> derives G (observed K n z C rawType)) :
 paired_reads.
Proof.
 pose (grades := and_left _ _ _ (and_right _ _ _ formed0)).
 pose (reading := ArithmeticFusedPathDeclarationNestedLambda.reading G X Z n D A (r 3) A C ca i cb j (r 4) mm chart node grades).
 pose (price := ArithmeticDevelopedPhysicalOperandJoint.mark_from_alignment G p d old s r F (ArithmeticSelectedLambdaComparison.source X) n i j frame aligned reading).
 pose (original := ArithmeticUniformSweepBetaSource.returned G p old s d r F frame).
 assert (before : derives G (Le (Succ (r 14)) (s 6))) by (EAProofTactics.ProjectField.field original).
 pose (strict := left_equality _ _ _ _ (successor _ _ _ (symmetry _ _ _ (and_left _ _ _ price))) before).
 pose (fee := and_right _ _ _ price).
 apply and_intro;[exact (right_equality _ _ _ _ (symmetry _ _ _ (cap call)) (reflexive G (Succ d)))|
   apply and_intro;[exact strict|apply and_intro;[exact fee|apply and_intro;[|exact (purchase strict fee)]]]].
 exact body_read.
Qed.

Local Lemma paid_pair
 (purchase : derives G (Le (Succ i) (callee_grade s)) -> derives G (Le i d) -> derives G (observed K n z C rawType)) :
 paired_reads.
Proof.
 apply pair_at;[|exact purchase].
 exact (ArithmeticDevelopedOperandClock.body G K M R P p q e mid len peak pass d old s r mark flag h z rawBody W T call edges children post edge
    window tables deadline nn physical previous mk reserve mm (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ formed0))) operand model0 copy).
Qed.

(** The original physical argument can reduce to a lambda. At a low domain
    grade both reads are established even when the callee's typing table was
    allocated above the destination checker. *)
Theorem fresh_low rawTable (storage : derives G (model (it 153 (src mid)) rawTable (Succ (it 153 (src mid)))))
 (low : derives G (Le i (Succ Zero))) : paired_reads.
Proof.
 apply paid_pair;intros strict fee.
 pose (line := ArithmeticDevelopedClassifierOne.low G M K e mid len peak rawTable pass i window
       (transitive _ _ _ _ fee deadline) low mm mk cod_fund storage tables).
 apply (ArithmeticDevelopedTerminalRead.read G K e mid len peak pass n z C rawType i window tables nn cod mk cod_fund).
 exact (ArithmeticDevelopedClassifierRow.classifier G M K e mid len peak rawTable (pass 4) n D z A (r 3) C ca i cb j rawType
       window mm mk cod_fund storage nn scope cod formed0 endpoint line).
Qed.

(** An original application observation contains the classifier read at every
    domain grade. The operator can itself be an application. *)
Theorem fresh_original O f result (mo : derives G (conditions O)) (ok : derives G (ArithmeticTypedSourceTransfer.includes O K))
 (caller : derives G (ArithmeticTypedEnvironmentSyntax.typing O n D (binary TApp f (s 3)) result))
 (function_type : derives G (ArithmeticTypedEnvironmentSyntax.typing M n D f (pi A C))) : paired_reads.
Proof.
 apply paid_pair;intros strict fee.
 pose (actual := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edges)))).
 pose (machine := and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepSite.supplied0 call))).
 eapply (ArithmeticDevelopedClassifierOccurrence.at_result G O K M q n D f (s 3) result (r 6) z h A C
       _ _ rawType _ mo mm ok caller machine actual operand function_type (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ cod)
       (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ cod)).
 intros J g script more read0;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 eapply ArithmeticDevelopedPhysicalOperandPredecessor.pack;exact read0.
Qed.
(** At a changed occurrence the next stage pays for the actual head
    observer. Its classifier can have any grade allowed by the firing.
    The original rule need only have recorded the raw substitution. *)
Theorem fresh_stage rem extra O N H E U Q table
 (parent : ArithmeticProjectedSweepWindow.paid G e mid (Succ rem) peak)
 (budget : derives G (Le (parent_clock s) (Succ rem)))
 (bounds : derives G (ArithmeticFusedPathDeclarationSquarePrice.bounds (ArithmeticSourceLocations.at_model mid) (src mid)))
 (actual : M = ArithmeticTypedModelSyntax.instance (ArithmeticDevelopedClassifierTables.bill (ArithmeticSourceLocations.at_model mid)) O N H E)
 (codes : derives G (ArithmeticDevelopedClassifierTables.stored
       (ArithmeticTypedModelSyntax.storage (ArithmeticDevelopedClassifierTables.bill (ArithmeticSourceLocations.at_model mid))) O N H E))
 (new_raw : derives G (model (it 153 (it 26 (src mid))) table (Succ (it 153 (it 26 (src mid))))))
 (checker : derives G (model U Q (Succ U))) (operation : derives G (fact Q (Succ U) Substitute [Zero;z;C;rawType]))
 (rows : derives G (ArithmeticDevelopedClassifierStages.stages (ArithmeticDevelopedClassifierDescent.width (e 3) peak extra)
     (e 3) (e 5) (e 6) K peak (pass 4) rem)) : paired_reads.
Proof.
 pose (seed0 := ArithmeticDevelopedClassifierTables.bill (ArithmeticSourceLocations.at_model mid)).
 pose (next := ArithmeticDevelopedClassifierWindow.child mid seed0 O N H E).
 destruct (ArithmeticDevelopedClassifierDescent.purchase G e mid rem peak extra O N H E parent bounds codes) as [window1 [fit1 _]].
 pose proof (and_right _ _ _ fit1) as bound.
 change (derives G (Le (normal_bound (ArithmeticSourceLocations.at_model next)) (src next))) in bound.
 change (M = ArithmeticSourceLocations.at_model next) in actual;rewrite <-actual in bound.
 pose (earlier := ArithmeticDiscreteOrder.reflects _ _ _ (left_equality _ _ _ _ (cap call) budget)).
 apply pair_at.
 - pose (models := and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 call)).
   pose (subterms := ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode (p 1) (p 3) n (s 2) (s 3)
       (and_left _ _ _ models) (ArithmeticUniformSweepSite.source_scoped call)).
   pose (function_scope := ArithmeticUniformSweepSite.destination G p q d n (s 2) (binary TLam A (r 3))
       (ArithmeticUniformSweepSite.supplied0 call) (and_left _ _ _ subterms) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edges)))).
   pose (body_scope := and_right _ _ _ (ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode (p 1) (p 3) n A (r 3)
        (and_left _ _ _ models) function_scope)).
   pose (read_field := fun k => ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.ReadN [n;r 6;h;z] k operand).
   pose (body_ty := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ formed0))).
   pose (dep := transitive _ _ _ _ (read_field 0) bound).
   assert (checked : derives G (ArithmeticDevelopedClassifierRow.source K (src next) table n (r 6) (r 3) (r 9))).
   { eapply (ArithmeticDevelopedClassifierSource.at_inputs G K e next rem peak table n (r 6) (r 3) (r 9) (r 0) (r 1)
      window1 mk cod_fund new_raw dep (transitive _ _ _ _ (read_field 1) bound)
      (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 body_ty) bound)).
     - exists (p 1),(p 3);split;[exact (and_left _ _ _ models)|exact (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ frame)].
     - exists (p 1),(p 3);exact (and_left _ _ _ models,body_scope).
     - exact (ArithmeticUniformSweepBetaSource.operation_model _ _ _ _ _ _ _ frame).
     - exact (ArithmeticUniformSweepBetaSource.contract _ _ _ _ _ _ _ frame). }
   exact (ArithmeticDevelopedOperandClock.body G K M R P p q e next rem peak pass d old s r mark flag h z rawBody W T call edges children post edge
       window1 tables earlier dep (ArithmeticDevelopedClassifierRow.value_at _ _ _ _ _ _ _ _ mk new_raw checked) previous mk reserve mm
       (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ formed0))) operand model0 copy).
 - intros strict fee.
 pose (norms := ArithmeticFusedZeroHead.children _ _ ArithmeticBinaryConstructors.PiNode _ _ _ mm (and_left _ _ _ formed0)).
 pose (grades := and_left _ _ _ (and_right _ _ _ formed0)). pose (dom := and_left _ _ _ grades). pose (codomain := and_right _ _ _ grades).
 assert (input : derives G (ArithmeticDevelopedClassifierRow.subject M n D z A C ca i cb)).
 { apply and_intro;[exact (and_intro _ _ _ endpoint (and_intro _ _ _ (and_intro _ _ _ (and_left _ _ _ dom)
                  (and_left _ _ _ norms)) (and_right _ _ _ dom)))|exact (and_intro _ _ _ (and_left _ _ _ codomain) (and_right _ _ _ norms))]. }
 pose proof mm as mz;rewrite actual in mz,input.
 exact (ArithmeticDevelopedClassifierDescent.changed G e mid rem peak extra K pass O N H E n D z A C ca i cb rawType U Q
     parent bounds codes (transitive _ _ _ _ fee earlier) mz mk cod_fund tables input checker operation rows).
Qed.
End FreshObserver.

Theorem at_firing : paired_reads.
Proof.
 apply finish_copy. intros strict fee.
 exact (ArithmeticDevelopedDomainGradeClock.classifier R1 inside G K M e mid len peak pass n D A(r 3)C z ca i cb j L body rawType
    mm formed0 endpoint literal(transitive _ _ _ _ fee deadline)scope cod window tables nn(literal_clock strict fee)mk cod_fund).
Qed.

Theorem at_argument : paired_reads.
Proof.
 apply finish_copy. intros strict fee.
 exact (ArithmeticDevelopedDomainGradeCases.classifier R1 inside G K M e mid len peak pass n D A(r 3)C z ca i cb j rawType
    mm formed0 endpoint(transitive _ _ _ _ fee deadline)scope cod window tables nn(argument_clock strict fee)mk cod_fund).
Qed.
End CopiedBeta.

(* Preserve the public callback name in both specializations. *)
Arguments at_firing G K B X Z R P R1 inside e mid len peak pass p d old s r F v b D C z h ca i cb j L
  body rawBody rawType W T mark flag call frame aligned post edge previous lower chart node window tables
  deadline nn physical cod model0 copy mb mm mk body_fund cod_fund room small limit syn aux nb tb formed0
  operand endpoint literal scope : rename.
Arguments at_argument G K B X Z R P R1 inside e mid len peak pass p d old s r F v b D C z h ca i cb j
  rawBody rawType W T mark flag call frame aligned post edge previous lower chart node window tables
  deadline nn physical cod model0 copy mb mm mk body_fund cod_fund room small limit syn aux nb tb formed0
  operand endpoint scope : rename.
End ArithmeticDevelopedPaidCopyClock.
Print Assumptions ArithmeticDevelopedPaidCopyClock.at_copy.
Print Assumptions ArithmeticDevelopedPaidCopyClock.at_terminal.
Print Assumptions ArithmeticDevelopedPaidCopyClock.invariant_bounded.
Print Assumptions ArithmeticDevelopedPaidCopyClock.at_prior.
Print Assumptions ArithmeticDevelopedPaidCopyClock.within_two.
Print Assumptions ArithmeticDevelopedPaidCopyClock.at_outer.
Print Assumptions ArithmeticDevelopedPaidCopyClock.at_firing.
Print Assumptions ArithmeticDevelopedPaidCopyClock.at_argument.
Print Assumptions ArithmeticDevelopedPaidCopyClock.fresh_low.
Print Assumptions ArithmeticDevelopedPaidCopyClock.fresh_original.
Print Assumptions ArithmeticDevelopedPaidCopyClock.fresh_stage.
