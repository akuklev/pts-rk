(** Allocate the compact substitution checker and the larger typing observer
    at the actual source of an operand. The configuration uses the six typed
    root coordinates of that source. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ArithmeticEquality ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticTypedSourceTransfer
 ArithmeticSourceBinderOffsets ArithmeticFusedSourceTreeEntry ArithmeticDevelopedCompactPackage ArithmeticProjectedBinderBudget
 ArithmeticProjectedBinderOffsets ArithmeticOffsetOutputObserver ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticSelectedDeclarationTransport ArithmeticTypedModelSyntax ArithmeticSelectedStampWitness ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticEnvironmentLengthBounds
 ArithmeticProjectedSweepWindow ArithmeticDevelopedProjectedHistory ArithmeticDevelopedClassifierCost ArithmeticDevelopedClassifierTables
 ArithmeticDevelopedClassifierStageInduction ArithmeticDevelopedClassifierRow ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticSourceApplicationObservations ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticFusedOperandScene
 ArithmeticFusedPathDeclarationOlderStep ArithmeticFusedPathDeclarationSelected ArithmeticFusedSymbolicDeclarationMap
 ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedSymbolicOffsetEvidence ArithmeticProjectedSortedLookup
 ArithmeticRankStampNodes ArithmeticFusedSourceTreeReadTyping ArithmeticFusedSymbolicTargetWindow ArithmeticAuxiliaryTypingConstructors.
Module ArithmeticDevelopedOriginalOperandBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation cash:=ArithmeticDevelopedCompactPackage.funded.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation bank:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation input:=ArithmeticSourceBinderOffsets.input. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ceil:=ArithmeticFusedPathDeclarationProductWindow.ceiling. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation base:=ArithmeticSourceLocations.at_model.
Local Ltac numeral:=apply Nat.leb_le;vm_compute;reflexivity.
Local Opaque iterate.

Definition controls n D u A c i (j:nat):=nth j [n;D;u;A;Zero;Zero;Zero;c;i] Zero.

Lemma move_input G P Q n D u A c i (into:derives G (inc P Q)) (root:derives G (input P n D u A c i)):
 derives G (input Q n D u A c i).
Proof.
 apply and_intro;[eapply ArithmeticFusedSourceTreeEntry.transfer;[exact into|exact (and_left _ _ _ root)]|].
 apply and_intro;[eapply ArithmeticFusedSourceTreeEntry.transfer;[exact into|exact (and_left _ _ _ (and_right _ _ _ root))]|].
 exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural [c;i] into (and_right _ _ _ (and_right _ _ _ root))).
Qed.

Local Lemma assemble G Q K F T R peak n D u A c i (M:=dst F T R)
 (mq:derives G (conditions Q)) (size:derives G (bounds Q peak)) (root:derives G (input Q n D u A c i))
 (offset:derives G (alloc F (wide peak))) (mm:derives G (conditions M))
 (mk:derives G (conditions K)) (ks:derives G (bounds K (ceil peak))):
 bank G Q K M F T R (wide peak) peak (controls n D u A c i).
Proof.
 pose (ok:=and_left _ _ _ offset). pose (capacity:=and_left _ _ _ (and_right _ _ _ offset)).
 assert (old:derives G (inc Q (src F))).
 { apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mq)|apply and_intro].
   - apply and_intro;[exact (ArithmeticTypingOffsetSetup.source_original _ _ ok)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ ok)].
   - assert (fits:derives G (Le peak (ArithmeticTypingOffsetParameters.src_bound F))).
     { eapply transitive;[apply (increasing 2471)|];eapply transitive;[apply (increasing 390)|exact capacity]. }
     apply and_intro;eapply transitive;[exact (and_left _ _ _ size)|exact fits|exact (and_right _ _ _ size)|exact fits]. }
 pose (reserved:=ArithmeticFusedPathDeclarationAllocation.reserve G F T R peak offset).
 pose (src0:=move_input _ _ _ _ _ _ _ _ _ old root).
 constructor.
 - apply and_intro;[exact mq|apply and_intro;[exact mm|apply and_intro;[exact offset|]]].
   apply and_intro;[eapply transitive;[exact (and_left _ _ _ size)|apply increasing]|apply and_intro].
   + eapply transitive;[exact (and_right _ _ _ size)|apply increasing].
   + exact src0.
 - apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mq)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mm)|]].
   apply and_intro.
   + eapply transitive;[exact (and_left _ _ _ size)|];eapply transitive;[apply (increasing 3413)|exact (and_left _ _ _ reserved)].
   + eapply transitive;[exact (and_right _ _ _ size)|];eapply transitive;[apply (increasing 3413)|exact (and_right _ _ _ reserved)].
 - exact reserved.
 - exact size.
 - exact mk.
 - exact ks.
 - exact mm.
 - apply height_monotone;numeral.
Qed.

Lemma at_root G Q K F T R peak n D u A c i (M:=dst F T R) (r:=controls n D u A c i)
 (rs:bank G Q K M F T R (wide peak) peak r)(root:derives G (input Q n D u A c i)):
 derives G (ArithmeticFusedOperandScene.scene Q F peak r n Zero (binary GExtend D A) D u).
Proof.
 pose (cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs).
 pose (off:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))).
 pose (origin:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ cfg))))).
 pose (mq:=and_left _ _ _ cfg). pose (size:=ArithmeticFusedPathDeclarationProductRanks.qsize rs).
 pose (typed0:=and_left _ _ _ root).
 apply and_intro.
 - apply ArithmeticFusedSymbolicTargetWindow.initial. eapply transitive;[exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 (and_left _ _ _ typed0))|].
   eapply transitive;[exact (and_right _ _ _ size)|apply increasing].
 - apply and_intro;[apply arithmetic,addition_zero|]. apply and_intro.
   + eapply (ArithmeticFusedSymbolicOffsetEvidence.pack _ _ _ _ _ _ _ _ _ A);apply and_intro.
     * exact (ArithmeticProjectedBinderOffsets.initial G F n D u A c i (and_left _ _ _ off) origin).
     * apply and_intro.
       -- apply (ArithmeticProjectedSortedLookup.initial G F (wide peak) Q D A off mq).
          eapply transitive;[exact (and_left _ _ _ size)|apply increasing].
       -- eapply ArithmeticFusedSourceTreeEntry.transfer;[exact (ArithmeticFusedPathDeclarationProductRanks.incl rs)|exact typed0].
   + apply and_intro;[apply ArithmeticFusedSymbolicDeclarationMap.initial|]. apply and_intro.
     * exact (ArithmeticFusedPathDeclarationSelected.initial _ _ _ _ _ _ r D cfg).
     * apply and_intro;[exact (ArithmeticFusedPathDeclarationOlderStep.initial _ _ _ _ _ _ r cfg)|].
       apply imp_intro;eapply (ArithmeticFusedPathDeclarationSourcePrefix.initial _ _ _ _ _ _ r (under _ _ _ cfg)).
       exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Wf [Succ n;binary GExtend D A] 1 (here _ _)).
Qed.

Definition offer_for G Q peak n D u A c i (receipt:parameters -> (nat->nat) -> formula) goal:=forall J f K F T R,mv G J f ->
 bank J (rm f Q) K (dst F T R) F T R (wide (rn f peak)) (rn f peak)
   (controls (rn f n) (rn f D) (rn f u) (rn f A) (rn f c) (rn f i)) ->
 derives J (ArithmeticFusedOperandScene.scene (rm f Q) F (rn f peak)
   (controls (rn f n) (rn f D) (rn f u) (rn f A) (rn f c) (rn f i))
   (rn f n) Zero (binary GExtend (rn f D) (rn f A)) (rn f D) (rn f u)) ->
 derives J (cash (rn f peak) K) -> derives J (receipt (dst F T R) f) ->
 derives J (rename_formula f goal).

Definition offer G Q peak n D u A c i goal:=offer_for G Q peak n D u A c i
 (fun M f=>bounds M (iterate 3590 (rn f peak))) goal.
Definition at_destination G Q Z peak n D u A c i goal:=offer_for G Q peak n D u A c i
 (fun M f=>inc M (rm f Z)) goal.

Theorem allocate G Q peak n D u A c i goal (mq:derives G (conditions Q))
 (size:derives G (bounds Q peak)) (root:derives G (input Q n D u A c i)) (use:offer G Q peak n D u A c i goal):
 derives G goal.
Proof.
 eapply (ArithmeticDevelopedCompactPackage.allocate G peak);intros J f K m mk ks fund.
 eapply (ArithmeticProjectedBinderBudget.construct J (wide (rn f peak)));intros L g F next offset.
 eapply (ArithmeticOffsetOutputObserver.observe L F (rn g (wide (rn f peak))) _ offset).
 intros H h T R last mm;rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose (later:=ArithmeticSourceStageSelection.compose _ _ _ _ _ next last).
 pose (all0:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m later).
 pose (fin:=fun k=>h(g(f k))). pose (tail:=fun k=>h(g k)).
 pose proof (last _ offset) as off;rewrite ArithmeticProjectedBinderBudget.allocation_ren in off.
 rewrite !ArithmeticFusedPathDeclarationAllocation.wide_ren,!ArithmeticEquality.rename_term_comp in off.
 pose proof (later _ fund) as money;rewrite ArithmeticDevelopedCompactPackage.funded_ren,ArithmeticEquality.rename_term_comp in money.
 pose proof (later _ ks) as small;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename,ArithmeticEquality.rename_term_comp in small.
 assert (rs:bank H (rm fin Q) (rm tail K) (dst (rf h F) T R) (rf h F) T R (wide (rn fin peak)) (rn fin peak)
   (controls (rn fin n) (rn fin D) (rn fin u) (rn fin A) (rn fin c) (rn fin i))).
 { apply assemble;[lift all0 mq conditions_rename|lift all0 size ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|
     lift all0 root ArithmeticSourceBinderOffsets.input_ren|exact off|exact mm|lift later mk conditions_rename|].
   pose (room:=height_monotone 1106 1150 ltac:(numeral) H (rn fin peak)).
   apply and_intro;eapply transitive;[exact (and_left _ _ _ small)|exact room|exact (and_right _ _ _ small)|exact room]. }
 apply (use H fin (rm tail K) (rf h F) T R all0 rs).
 - eapply at_root;[exact rs|lift all0 root ArithmeticSourceBinderOffsets.input_ren].
 - exact money.
 - pose proof (ArithmeticFusedPathDeclarationAllocation.compact H (rf h F) T R _ off) as limit.
   unfold wide in limit;rewrite <-iterate_add in limit;exact limit.
Qed.

Local Lemma reflects k G a b : derives G (Le (iterate k a) (iterate k b)) -> derives G (Le a b).
Proof. induction k;[exact (fun x=>x)|intro h;apply IHk,ArithmeticEnvironmentLengthBounds.exponent_reflects;exact h]. Qed.

(** The fresh classifier's two tables fit the peak even after its checker
    changes. The window has 432 levels at its start and 48 at its end. *)
Theorem at_classifier G e mid rem peak extra K pass raw X r0 n0 t0 h0 n D u A C c i j goal
 (acct:ArithmeticDevelopedClassifierStageInduction.account G e mid rem peak extra K pass raw)
 (input0:derives G (ArithmeticDevelopedClassifierRow.subject (base mid) n D u A C c i j))
 (mq:derives G (conditions (obs X))) (into:derives G (inc (base mid) (obs X)))
 (instance:obs X=ArithmeticTypedModelSyntax.instance (ArithmeticDevelopedClassifierTables.bill (base mid)) r0 n0 t0 h0)
 (use:offer G (obs X) peak n D u A c i goal) : derives G goal.
Proof.
 pose (fit:=ArithmeticDevelopedClassifierStageInduction.source_fits acct).
 pose (window:=ArithmeticDevelopedClassifierStageInduction.window acct).
 pose (w:=ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ window).
 assert (room:derives G (Le (iterate 11 (ArithmeticProjectedSweepWindow.source mid)) peak)).
 { apply (reflects 48). unfold ArithmeticProjectedSweepWindow.source. rewrite <-!iterate_add.
   eapply transitive;[apply (height_monotone _ 432);numeral|exact w]. }
 apply (allocate G (obs X) peak n D u A c i _ mq);[|exact (move_input _ _ _ _ _ _ _ _ _ into (and_left _ _ _ input0))|exact use].
 rewrite instance. apply and_intro;eapply transitive;[apply ArithmeticDevelopedClassifierCost.syntax_bound|exact room|
   apply ArithmeticDevelopedClassifierCost.normal_bound|exact room];[exact (and_left _ _ _ fit)|exact (and_right _ _ _ fit)|
   exact (and_left _ _ _ fit)|exact (and_right _ _ _ fit)].
Qed.
Lemma at_rules G Q Z peak n D u A c i goal (paid:derives G (ArithmeticFusedPathDeclarationAllocation.budget Q Z peak))
 (root:derives G (input Q n D u A c i)) (use:at_destination G Q Z peak n D u A c i goal):derives G goal.
Proof.
 eapply (allocate G Q peak n D u A c i goal (and_left _ _ _ paid)
   (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ paid))) root).
 intros J f K F T R more rs place money size.
 apply (use J f K F T R more rs place money).
 pose proof (more _ paid) as dest;rewrite ArithmeticFusedPathDeclarationAllocation.budget_ren in dest.
 pose (room:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ dest))).
 exact (ArithmeticFusedSourceTreeReadTyping.include J (dst F T R) (rm f Z) (iterate 3590 (rn f peak)) 0
   (ArithmeticFusedPathDeclarationProductRanks.normal rs) (and_left _ _ _ (and_right _ _ _ dest))
   (and_left _ _ _ size) (and_right _ _ _ size) (and_left _ _ _ room) (and_right _ _ _ room)).
Qed.

Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z goal
 (obs0:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (use:at_destination G (base w) (base b) v (p 2) (p 3) (wx 7) (wa 7) (p 11) (p 12) goal):derives G goal.
Proof. eapply at_rules;[exact (ArithmeticFusedPathDeclarationAllocation.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs0)|
 exact (ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs0)|exact use]. Qed.

Theorem application G b e mid stop r d h C p w s mode v q j k u z goal
 (obs0:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z)
 (use:at_destination G (base mid) (base stop) v (p 0) (p 1) (w 2) (w 10) (w 14) (w 15) goal):derives G goal.
Proof. eapply at_rules;[exact (ArithmeticFusedPathDeclarationAllocation.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs0)|
 exact (ArithmeticSourceBinderOffsets.application_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs0)|exact use]. Qed.
End ArithmeticDevelopedOriginalOperandBudget.
Print Assumptions ArithmeticDevelopedOriginalOperandBudget.at_root.
Print Assumptions ArithmeticDevelopedOriginalOperandBudget.allocate.
Print Assumptions ArithmeticDevelopedOriginalOperandBudget.at_classifier.
Print Assumptions ArithmeticDevelopedOriginalOperandBudget.beta.
Print Assumptions ArithmeticDevelopedOriginalOperandBudget.application.
