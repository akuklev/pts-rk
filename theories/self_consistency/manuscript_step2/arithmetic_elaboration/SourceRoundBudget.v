(** Buy the source cap's actual scope carrier at the first round digit.
    Run c+1 degrees on that carrier using the original binary-root frame. *)
From ManuscriptArithmeticElaboration Require Import SourceCapRoot.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticPass Require RawViews Workspace.
From ManuscriptPassRounds Require RoundSource RoundRun RoundSlot.
From ManuscriptPassSize Require RankWindow LiteralStages TraceWindow.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticTowerFixedIteration
 ArithmeticScopeCarrier ArithmeticSourceWindowBudget ArithmeticNumeralDeductions ArithmeticNumeralExponent
 ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticTowerRowSyntax ArithmeticBoundedDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition levels:=ArithmeticTermTowerBounds.height(SourceCapRoot.raw_width(Var 0)).
Lemma setup_height:levels<=2048.
Proof. vm_compute;lia. Qed.
Lemma width_ren Q f:rn f(SourceCapRoot.raw_width Q)=SourceCapRoot.raw_width(rn f Q).
Proof. unfold SourceCapRoot.raw_width,Workspace.price;cbn[rename_term];
 rewrite ArithmeticScopeCarrier.scope_limit_rename,TagPackets.ceiling_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma price G Q v (H:derives G(Le Q v)):derives G(Le(SourceCapRoot.raw_width Q)(it levels v)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (SourceCapRoot.raw_width(Var 0)) G (fun _=>Q)v(fun _=>H))as P.
 unfold SourceCapRoot.raw_width,Workspace.price in P;cbn [subst_term] in P;
 rewrite ArithmeticScopeCarrier.scope_limit_subst,TagPackets.ceiling_sub,ArithmeticTermTowerBounds.iterate_subst in P;exact P.
Qed.
Definition frame (e:nat->term):=RankWindow.input(e 0)(e 1)(e 2)(e 3)(e 4)(e 5)(e 6)(e 7)(e 8)(e 9)(e 10)(e 11).
Definition at_seed (e:nat->term):=RoundSource.start_position(e 10)(e 5).
Definition job (e:nat->term) W R n x y:=RoundSource.scheduled (Succ(e 3)) Zero W R n x y(e 6)(e 7)(e 8)(e 9)(e 10)(e 5).
Definition act (f:term->term) (e:nat->term):=fun j=>f(e j).
Lemma frame_ren e f:rename_formula f(frame e)=frame(act(rn f)e).
Proof. unfold frame,RankWindow.input;cbn[rename_formula];rewrite model_rename,ArithmeticTypedSourceTreeViews.root_point_rename,RankWindow.fields_ren;reflexivity. Qed.
Lemma base_ren e f:rn f(at_seed e)=at_seed(act(rn f)e).
Proof. unfold at_seed,RoundSource.start_position,TraceWindow.source_levels,RoundSlot.rate;cbn[rename_term];rewrite !ArithmeticCallSyntax.numeral_rename;reflexivity. Qed.
Lemma source_room G e:derives G(Le(ArithmeticTowerFixedIteration.advance levels(e 10))(at_seed e)).
Proof.
 eapply left_equality;[apply symmetry,ArithmeticTowerFixedIteration.advance_add|].
 apply ArithmeticAdditionOrder.monotone;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply right_equality;[apply symmetry,ArithmeticNumeralExponent.power|].
 apply (ArithmeticNumeralDeductions.order 2048 levels);exact setup_height.
Qed.
Lemma cover G e z (F:derives G(frame e))(end_at:derives G(Le(at_seed e)(e 6)))
 (digit:derives G(ArithmeticBoundedDigits.digitF(e 9)(e 8)(at_seed e)z)):
 derives G(Le(SourceCapRoot.raw_width(e 0))z).
Proof.
 pose(r:=and_right _ _ _ (and_right _ _ _ F)).
 eapply transitive;[apply(price G (e 0)(e 11));exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ r)))|].
 eapply ArithmeticSourceWindowBudget.repeated;[exact(and_left _ _ _ r)|apply source_room|exact end_at|
 exact(and_left _ _ _ (and_right _ _ _ r))|exact digit].
Qed.
Lemma result_ren e W R n x y f:rename_formula f(RoundRun.result(job e W R n x y))=
 RoundRun.result(job(act(rn f)e)(rn f W)(rn f R)(rn f n)(rn f x)(rn f y)).
Proof. rewrite RoundRun.result_ren;unfold job,RoundSource.scheduled;cbn[RoundRun.map_request].
 reflexivity. Qed.
Theorem execute G e W R n x y (F:derives G(frame e))(fits:derives G(Le W(SourceCapRoot.raw_width(e 0))))
 (degree:derives G(Le(e 3)W))(raw:derives G(model W R(Succ W)))
 (sx:derives G(RawViews.sc W R n x))(sy:derives G(RawViews.sc W R n y)):
 derives G(RoundRun.result(job e W R n x y)).
Proof.
 pose(sg:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))).
 pose(last:=LiteralStages.fits _ _ _ _ _ _ _ _ _ _ _ _ _ _ F (reflexive G (Succ(e 3)))).
 assert(end_at:derives G(Le(at_seed e)(e 6))).
 { eapply transitive with(t:=RoundSlot.index(RoundRun.params(job e W R n x y))(Succ(e 3)));[apply ArithmeticAdditionCancellation.extend_right|].
   eapply left_equality;[apply symmetry;exact(RoundSource.final_position G (Succ(e 3)) Zero W R n x y(e 6)(e 7)(e 8)(e 9)(e 10)(e 5))|exact last]. }
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ _ _ sg end_at);intros J f z m small D.
 rewrite result_ren. pose proof(m _ F)as frameJ;rewrite frame_ren in frameJ.
 pose proof(m _ raw)as rawJ;rewrite model_rename in rawJ.
 pose proof(m _ sx)as X;rewrite RawViews.sc_ren in X. pose proof(m _ sy)as Y;rewrite RawViews.sc_ren in Y.
 pose proof(m _ fits)as fit;cbn[rename_formula]in fit;rewrite width_ren in fit.
 pose proof(m _ end_at)as endJ;cbn[rename_formula]in endJ;rewrite base_ren in endJ.
 rewrite base_ren in D.
 eapply RoundSource.from_previous;[exact frameJ|apply reflexive|exact D|apply reflexive| | |exact rawJ|exact X|exact Y].
 - eapply transitive;[exact fit|exact(cover _ _ _ frameJ endJ D)].
 - eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|].
   apply ArithmeticSuccessorDeductions.successor_monotone;exact(m _ degree).
Qed.
Print Assumptions setup_height.
Print Assumptions cover.
Print Assumptions execute.
