(** Re-run an independently observed factor in the paid pass tables.
    Equal-length determinism identifies even a nonnormal observed value.
    A normal value then has a read in the compact checker selected by EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticSourceLocations ArithmeticFusedHiddenFactorHistories ArithmeticFusedHiddenSweepWindow ArithmeticFusedHiddenRawHistory ArithmeticParallelPassData
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticParallelRoundResources ArithmeticProjectedSweepTerms ArithmeticTypedSourceLocalSweeps
 ArithmeticSourceBinderLayout ArithmeticSourceWindowBudget ArithmeticSourceModelWitnesses ArithmeticFusedSymbolicPlateauSweep ArithmeticProjectedRawInput
 ArithmeticCapturedArgumentEndpoint ArithmeticGuardedJointHistoryReturn ArithmeticLambdaWorkerProfile ArithmeticTypedSourceParallelContractum ArithmeticTowerFixedIteration ArithmeticMultiplicationOrder
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTypedSourceGreedyReplay ArithmeticTypedSourceSuperReplayHeight ArithmeticNeutralTraceReadback
 ArithmeticFusedOperandDigitBudget ArithmeticFusedPaidFiringRead ArithmeticNormalHistorySyntax ArithmeticTypedSourcePackets ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments
 ArithmeticLocalAssignments ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticNeutralSquarePrice ArithmeticSingleModelSelection.
Module ArithmeticFusedHiddenFactorRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation win:=ArithmeticFusedHiddenSweepWindow.source. Local Abbreviation input:=ArithmeticFusedHiddenFactorHistories.input.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Opaque iterate.

Definition scope G e mid stop grade v q n x (w:win G e mid stop grade v q)(h:derives G(input v q(digit mid)n x)):sc G n x.
Proof.
 exists(ArithmeticParallelPassBounds.scopes v),(q 2);split;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (ArithmeticFusedHiddenSweepWindow.passes w))))|exact(and_left _ _ _ h)].
Qed.
Definition replay v q n x y len:=And(Le(Add n y)v)(pre(runs v)(q 4)n x y len).
Lemma replay_ren v q n x y len g:rename_formula g(replay v q n x y len)=replay(rn g v)(rr g q)(rn g n)(rn g x)(rn g y)(rn g len).
Proof. unfold replay;cbn[rename_formula rename_term];rewrite ArithmeticLambdaWorkerProfile.prefix_rename,ArithmeticParallelPassBounds.runs_rename;reflexivity. Qed.

Theorem align G e mid stop grade v q p n x y i (w:win G e mid stop grade v q)(data:derives G(input v q(digit mid)n x))
 (rounds:derives G(Le i(Succ grade)))(fp:derives G(frame p))(seen:derives G(pre(p 0)(p 5)n x y i)):derives G(replay v q n x y i).
Proof.
 pose(j:=ArithmeticTowerFixedIteration.advance 384(index mid)). pose(k:=ArithmeticTypedSourceLocalSweeps.final mid grade).
 pose(room:=and_right _ _ _ (ArithmeticFusedHiddenSweepWindow.window w)).
 eapply(ArithmeticProjectedSweepTerms.within G(e 4)(e 3)(e 5)(e 6)q j(iterate 384(digit mid))n x i k v _ (ArithmeticFusedHiddenSweepWindow.passes w)
 (ArithmeticFusedHiddenSweepWindow.tower w)(and_right _ _ _ room)(ArithmeticFusedHiddenSweepWindow.terminal w)).
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone;exact rounds.
 - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,ArithmeticSourceBinderLayout.ordered|exact(and_left _ _ _ room)].
 - exact(and_right _ _ _ data).
 - exact(scope _ _ _ _ _ _ _ _ _ w data).
 - intros J f z H m path;rewrite replay_ren. pose(p1:=shared(rn f v)(rr f q)).
   pose(fr:=ArithmeticTypedSourceParallelContractum.shared_model J(rn f v)(rr f q)ltac:(lift m (ArithmeticFusedHiddenSweepWindow.passes w) ArithmeticParallelPassBounds.ready_rename)).
   pose(word:=and_left _ _ _ path). pose(got:=ArithmeticLambdaWorkerProfile.prefix_value _ _ _ _ _ _ _ _ word).
   pose(eq0:=ArithmeticCapturedArgumentEndpoint.paired J p1(rr f p)(rn f n)(rn f x)(rn f x)z(rn f y)(rn f i)
     fr ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)(eq_reflexivity _ _)got ltac:(lift m seen ArithmeticLambdaWorkerProfile.prefix_rename)).
   apply and_intro;[eapply left_equality;[exact(addition_right _ _ _ (rn f n)eq0)|exact(and_right _ _ _ path)]|].
   apply ArithmeticLambdaWorkerProfile.prefix_value with(P:=H).
   exact(ArithmeticFusedSymbolicPlateauSweep.rename_history J p1(rn f n)(rn f x)(rn f x)z(rn f y)(rn f i)H(eq_reflexivity _ _)eq0 word).
Qed.

Definition readable K v n x y:=ArithmeticBoundedQuantifierBlocks.exists_block 1(iterate 1077 v)
 (read(up_parameters 1 K)(up 1 n)(up 1 x)(Var 0)(up 1 y)).
Lemma readable_ren K v n x y f:rename_formula f(readable K v n x y)=readable(rename_parameters f K)(rn f v)(rn f n)(rn f x)(rn f y).
Proof. unfold readable;rewrite ArithmeticBoundedClauseSyntax.block_rename,iterate_rename,ArithmeticTypedSourcePackets.read_rename,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G K v n x y h (size:derives G(Le h(iterate 1077 v)))(rd:derives G(read K n x h y)):derives G(readable K v n x y).
Proof. unfold readable;eapply(ArithmeticWitnessAssignments.witnesses G 1 _ _ (fun _=>h));[intros;exact size|].
 rewrite ArithmeticTypedSourcePackets.read_subst,parameters_assign,!ArithmeticLocalAssignments.assign_up;exact rd. Qed.
Lemma use G K v n x y X (h:derives G(readable K v n x y))
 (go:forall J g d,mv G J g->derives J(read(rename_parameters g K)(rn g n)(rn g x)d(rn g y))->derives J(rename_formula g X)):derives G X.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact h];unfold ArithmeticQuantifierBlocks.raise.
 eapply(go _ (fun j=>1+j)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Qed.

Theorem compact G e mid stop grade v q p K N n x y i (w:win G e mid stop grade v q)(data:derives G(input v q(digit mid)n x))
 (rounds:derives G(Le i(Succ grade)))(fp:derives G(frame p))(seen:derives G(pre(p 0)(p 5)n x y i))(mn:derives G(conditions N))(normal:derives G(nf N n y))
 (mk:derives G(conditions K))(bs:derives G(Le(iterate 1077 v)(syntax_bound K)))(bn:derives G(Le(iterate 1077 v)(normal_bound K))):derives G(readable K v n x y).
Proof.
 pose(path:=align _ _ _ _ _ _ _ _ _ _ _ _ w data rounds fp seen).
 pose(S0:=ArithmeticFusedHiddenSweepWindow.passes w). pose(P:=shared v q).
 pose(fr:=ArithmeticTypedSourceParallelContractum.shared_model _ _ _ S0).
 pose(input0:=transitive _ _ _ _ (and_right _ _ _ data)(ArithmeticFusedHiddenRawHistory.start _ _ _ _ _ _ _ w)).
 pose(nn:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G n x)input0).
 pose(xx:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n x)input0).
 pose(yy:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G n y)(and_left _ _ _ path)).
 pose(top:=increasing 256 G v).
 pose(pk:=ArithmeticNeutralTraceReadback.read G P v n x y i N fr mn normal(scope _ _ _ _ _ _ _ _ _ w data)
 (transitive _ _ _ _ nn top)(transitive _ _ _ _ xx top)(transitive _ _ _ _ xx(ArithmeticParallelRoundResources.global_bound _ _))(and_right _ _ _ path)).
 assert(run:derives G(Le(runs v)(iterate 650 v)))by(eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.graph|apply height_monotone;lia]).
 assert(fee:derives G(ArithmeticNeutralTraceReadback.fields P i v)).
 {apply and_intro;[exact run|apply and_intro;[|apply and_intro]].
  - eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|apply height_monotone;lia].
  - eapply transitive;[apply ArithmeticTypedSourceGreedyReplay.forms_price|apply height_monotone;lia].
  - eapply(ArithmeticGuardedJointHistoryReturn.open_prefix G P n x y i _ (and_right _ _ _ path));intros J g m L tr.
    cbn[rename_formula];rewrite iterate_rename;eapply transitive;[exact(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ tr)|].
    pose proof(m _ run)as r;cbn[rename_formula]in r;rewrite iterate_rename in r;exact r. }
 pose(cost:=ArithmeticFusedOperandDigitBudget.package G P n y i v nn(transitive _ _ _ _ yy(increasing 652 G v))fee).
 eapply(ArithmeticFusedPaidFiringRead.open_paid G K _ n x y(iterate 1077 v)_ mk pk cost bs bn).
 intros J f d m lim rd;rewrite readable_ren;rewrite iterate_rename in lim;eapply pack;[exact lim|exact rd].
Qed.
End ArithmeticFusedHiddenFactorRead.
Print Assumptions ArithmeticFusedHiddenFactorRead.align.
Print Assumptions ArithmeticFusedHiddenFactorRead.compact.
