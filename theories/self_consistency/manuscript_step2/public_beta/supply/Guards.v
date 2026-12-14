From SubstitutionBinders Require Import Ops.
From BetaSupply Require Replay Operand.
From RetainedCut Require Seed Lower.
From LocalLookup Require PairedEdge RuleWidth.
From CutTransform Require SubstRules.
From CutReplay Require PriceValue.
From TreePilot Require Complete.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery
 ArithmeticNaturalTotality ArithmeticNumericFiniteModel ArithmeticTermTowerBounds
 ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticGroundClauseConstruction ArithmeticCheckerRules
 ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticArgumentPruning ArithmeticTypedSourceTreeViews
 ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation U := (unary TSort).
Local Abbreviation z := (U (nc 0)).
Local Abbreviation ctx := (binary GExtend).
Local Abbreviation mem M W := (Projected.member M (Succ W)).
Local Abbreviation frame := ArithmeticParallelPassObservation.frame.
Local Abbreviation obs := ArithmeticParallelPassObservation.obs.
Local Opaque Seed.pad.

Lemma size_of_depth G K V R n ds (m : derives G (model V R (Succ V)))
 (sn : derives G (fact R (Succ V) Natural [ds;Succ n])) (hn : derives G (Le n K)) :
 derives G (Le ds (it 29 K)).
Proof.
 eapply (PairedEdge.tables G (it 29 K)). intros J f P M more md _.
 cbn [rename_formula] . rewrite !ArithmeticTermTowerBounds.iterate_rename in md |- *.
 pose proof (more _ m) as sm. rewrite model_rename in sm.
 pose proof (more _ sn) as s. rewrite fact_rename in s.
 set (e := ArithmeticNumericEnvelopes.head_limit (Succ (Var 0))).
 pose proof (ArithmeticTermTowerBounds.expression_bound e J (fun _ => rn f n) (rn f K) (fun _ => more _ hn)) as cost.
 unfold e at 1 in cost. rewrite ArithmeticNumericEnvelopes.head_limit_subst in cost.
 assert (lim : derives J (Le (ArithmeticNumericEnvelopes.head_limit (Succ (rn f n))) (it 29 (rn f K)))).
 { eapply transitive; [exact cost|apply ArithmeticTermTowerBounds.height_monotone; vm_compute;lia]. }
 pose (actual := ArithmeticNaturalModelRecovery.recover _ _ _ _ _ _ _ sm md lim s).
 exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 actual)).
Qed.

Lemma extension_size G K D (h : derives G (Le D K)) : derives G (Le (ctx D z) (it 29 K)).
Proof.
 pose proof (Seed.charge G K (ctx (Var 0) z) (fun _=>D) _ eq_refl
    ltac:(rewrite PriceValue.replay_value;vm_compute;lia) (fun _=>h)) as cost.
 rewrite ArithmeticContextInsertionSyntax.binary_subst in cost.
 eapply transitive; [exact cost|]. eapply transitive; [apply Seed.ceiling|apply ArithmeticTermTowerBounds.height_monotone;lia].
Qed.

Lemma scoped_output G Q V R w p n u x S (sm : derives G (model V R (Succ V)))
 (input : derives G (fact R (Succ V) Scope [n;u])) (bill : derives G (Le (Add n u) w))
 (physical : derives G (frame p)) (seen : derives G (obs p n u x))
 (destination : derives G (model (Seed.pad Q) S (Succ (Seed.pad Q))))
 (budget : derives G (Le (it 26 w) Q)) :
 derives G (And (Le (Add n x) Q) (fact S (Succ (Seed.pad Q)) Scope [n;x])).
Proof.
 eapply (Replay.observed _ _ _ _ _ _ _ _ _ sm input bill physical seen).
 intros J f H T m md sc price. cbn [rename_formula rename_term]; rewrite fact_rename. cbn [rename_term map]. rewrite Seed.pad_ren.
 pose proof (m _ budget) as b. cbn [rename_formula] in b; rewrite ArithmeticTermTowerBounds.iterate_rename in b.
 pose (funds := transitive _ _ _ _ price b). apply and_intro; [exact funds|].
 eapply Lower.scope; [exact md| | | |exact sc].
 - pose proof (m _ destination) as dest. rewrite model_rename in dest. cbn [rename_term] in dest. rewrite !Seed.pad_ren in dest. exact dest.
 - eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|exact funds].
 - eapply transitive; [apply ArithmeticDigitBounds.extend_left|exact funds].
Qed.

Lemma sort_at G Q S M d D n a (md : derives G (model (Seed.pad Q) S (Succ (Seed.pad Q))))
 (pm : derives G (Projected.model (Seed.pad Q) S M))
 (dn : derives G (fact S (Succ (Seed.pad Q)) Natural [d;n]))
 (cx : derives G (fact S (Succ (Seed.pad Q)) Context [n;D]))
 (sc : derives G (fact S (Succ (Seed.pad Q)) Scope [n;U a]))
 (wf : derives G (mem M (Seed.pad Q) (cj d D)))
 (hd : derives G (Le d Q)) (hD : derives G (Le D Q)) (hn : derives G (Le n Q)) (ha : derives G (Le a Q)) :
 derives G (mem M (Seed.pad Q) (tj d D (U a) z)).
Proof.
 eapply (Operand.with_grade _ _ _ _ _ _ md sc). intros J f av more g.
 pose proof (more _ md) as dest. rewrite model_rename in dest. cbn [rename_term] in dest. rewrite !Seed.pad_ren in dest.
 rewrite Seed.pad_ren in g.
 rewrite Complete.member_ren. cbn [rename_term]. rewrite Seed.pad_ren, ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticArgumentPruning.unary_rename.
 pose (hv := transitive _ _ _ _ (ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ dest
   (and_left _ _ _ g) (and_right _ _ _ g)) (more _ ha)).
 eapply Seed.sort_row with (n:=rn f n) (av:=av).
 - exact dest.
 - pose proof (more _ pm) as p. rewrite Complete.projected_ren,Seed.pad_ren in p. exact p.
 - pose proof (more _ dn) as s. rewrite fact_rename in s. cbn [rename_term map] in s;rewrite Seed.pad_ren in s. exact s.
 - pose proof (more _ cx) as c. rewrite fact_rename in c. cbn [rename_term map] in c;rewrite Seed.pad_ren in c. exact c.
 - exact g.
 - pose proof (more _ wf) as c. rewrite Complete.member_ren in c. cbn [rename_term] in c; rewrite Seed.pad_ren in c. unfold cj in c; rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCallSyntax.pair_rename in c.
   exact c.
 - intros [|[|[|[|[|[|i]]]]]];cbn [SubstRules.assign nth];
   first [exact (more _ hd)|exact (more _ hD)|exact (more _ hn)|exact (more _ ha)|exact hv|apply zero|destruct i;apply zero].
Qed.

Lemma extend G Q S M d D n ds (md : derives G (model (Seed.pad Q) S (Succ (Seed.pad Q))))
 (pm : derives G (Projected.model (Seed.pad Q) S M))
 (dn : derives G (fact S (Succ (Seed.pad Q)) Natural [d;n]))
 (cx : derives G (fact S (Succ (Seed.pad Q)) Context [n;D]))
 (sc : derives G (fact S (Succ (Seed.pad Q)) Scope [n;z]))
 (sn : derives G (fact S (Succ (Seed.pad Q)) Natural [ds;Succ n]))
 (dom : derives G (mem M (Seed.pad Q) (tj d D z z)))
 (caps : SubstRules.fields G Q [d;D;n;ds;z;nc 0;Zero]) :
 derives G (mem M (Seed.pad Q) (cj ds (ctx D z))).
Proof.
 pose (xs := SubstRules.assign [d;D;n;ds;z;nc 0;Zero]).
 eapply Projected.fire1; [exact pm| |exact dom].
 eapply (ArithmeticGroundClauseConstruction.original_instance G ArithmeticCheckerRules.rule_extend 66
   (Seed.pad Q) S xs); [reflexivity|exact md| |apply eq_reflexivity|apply eq_reflexivity| |].
 - intros i _. exact (transitive _ _ _ _ (caps i) (RetainedCut.Seed.start G Q (Succ Zero))).
 - change (derives G (values (predicate S (Succ (Seed.pad Q)))
    [invoke Natural [d;n];invoke Context [n;D];invoke Scope [n;z];invoke Natural [nc 0;Zero];invoke Natural [ds;Succ n]])).
   cbn [values formulas map];rewrite !predicate_inst. pose proof (Seed.zero_row _ _ _ md).
   repeat first [assumption|apply and_intro|apply eq_reflexivity].
 - eapply (RuleWidth.price G ArithmeticCheckerRules.rule_extend (it 5 Q) Zero xs);
   [apply nth_error_In with 1; reflexivity|apply Seed.floor0|].
   intro j. exact (transitive _ _ _ _ (caps j) (RetainedCut.Seed.start G Q Zero)).
Qed.
Print Assumptions scoped_output.
