(** Spend the original source rule's 26 rows per sweep on an arbitrary
    scoped intermediate in its existing pass tables. Restrict the tower
    to the particular terminal digit selected by that source rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration
 ArithmeticTermTowerBounds ArithmeticTowerPrefixDigits ArithmeticTowerLocalPrefix ArithmeticAdditionOrder ArithmeticMultiplicationOrder ArithmeticAdditionCancellation
 ArithmeticParallelPassBounds ArithmeticParallelRoundResources ArithmeticParallelRoundStep ArithmeticParallelRoundSyntax ArithmeticParallelRounds ArithmeticParallelRoundsCertificate
 ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticSourceBinderLayout ArithmeticSourceBinderTrip ArithmeticSourceApplicationSelection
 ArithmeticSourceApplicationObservations ArithmeticSourceBetaLeafCases ArithmeticTypedSourceLocalSweeps ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceLocalWindows
 ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation.
Module ArithmeticFusedHiddenSweepWindow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation last:=ArithmeticParallelRoundResources.last. Local Abbreviation advance:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final. Local Abbreviation dig:=ArithmeticBoundedDigits.digitF.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window. Local Abbreviation setup:=ArithmeticParallelRoundStep.setup.
Definition history v q n x i:=ArithmeticParallelRoundSyntax.trace(setup Zero v Zero Zero n q)x i.
Lemma history_ren v q n x i g:rename_formula g(history v q n x i)=history(rn g v)(rr g q)(rn g n)(rn g x)(rn g i).
Proof. unfold history;rewrite ArithmeticParallelRoundSyntax.trace_rename;reflexivity. Qed.
Record source G e mid stop grade v q:=Source {
 tower:derives G(supplied e);
 stage:derives G(ArithmeticSourceStageConstruction.funded e mid);
 window:derives G(win e mid stop 384(Succ grade));
 terminal:derives G(dig(e 6)(e 5)(final mid grade)v);
 passes:derives G(ready v q)}.
Arguments tower {G e mid stop grade v q} _. Arguments stage {G e mid stop grade v q} _.
Arguments window {G e mid stop grade v q} _. Arguments terminal {G e mid stop grade v q} _. Arguments passes {G e mid stop grade v q} _.
Local Ltac carry m h law := ea_transport m h law.
Local Opaque iterate.
Definition later G e mid stop grade v q J f (m:mv G J f)(s:source G e mid stop grade v q):
 source J(rr f e)(moved f mid)(moved f stop)(rn f grade)(rn f v)(rr f q).
Proof. constructor;[carry m(tower s)supplied_rename|carry m(stage s)ArithmeticSourceStageConstruction.funded_rename|
 carry m(window s)ArithmeticTypedSourceLocalWindows.window_ren|pose proof(m _ (terminal s))as d;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticTypedSourceLocalWindows.final_ren in d;exact d|
 carry m(passes s)ArithmeticParallelPassBounds.ready_rename]. Qed.

Theorem run G e mid stop grade v q n x i (s:source G e mid stop grade v q)
 (scoped:sc G n x)(rounds:derives G(Le i(Succ grade)))(small:derives G(Le(Add n x)(iterate 384(digit mid)))):
 derives G(history v q n x i).
Proof.
 pose(j:=advance 384(index mid)). pose(w:=iterate 384(digit mid)). pose(k:=final mid grade).
 pose(room:=and_right _ _ _ (window s)). pose(start:=and_right _ _ _ room).
 assert(kh:derives G(Le k(e 3)))by(eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,ArithmeticSourceBinderLayout.ordered|exact(and_left _ _ _ room)]).
 assert(jk:derives G(Le j k))by(apply ArithmeticAdditionCancellation.extend_right).
 assert(ik:derives G(Le(last j i)k))by(apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone;exact rounds).
 destruct scoped as [W [S0 [model0 scope0]]].
 eapply(ArithmeticTowerLocalPrefix.with_prefix G(e 3)(e 4)(e 5)(e 6)k v _ (tower s)kh(terminal s)).
 intros J f m U prefix digits;rewrite history_ren.
 pose(ready0:=ltac:(carry m(passes s)ArithmeticParallelPassBounds.ready_rename):derives J(ready(rn f v)(rr f q))).
 eapply(ArithmeticParallelRounds.run J(rn f k)(rn f v)(Succ(rn f v))U(rn f n)(rr f q)(rn f i)(rn f j)(rn f w)(rn f x)ready0 prefix).
 eapply(ArithmeticParallelRoundsCertificate.scoped_input J(rn f k)(rn f v)(Succ(rn f v))U(rn f n)(rr f q)(rn f x)(rn f i)(rn f j)(rn f w)(rn f W)(rn f S0)
 ready0 ltac:(carry m model0 model_rename)prefix).
 - exact(m _ ik).
 - eapply ArithmeticTowerPrefixDigits.retrieve;[exact digits|exact(m _ jk)|carry m start ArithmeticBoundedDigitSubstitution.bounded_digit_rename].
 - exact(m _ small).
 - carry m scope0 fact_rename.
Qed.

Definition beta G e a b c r d i k w p wa wc wt wx v q j h u z
 (o:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z):
 source G e w b(p 12)v q.
Proof. destruct o as [[tr orig basis0 raw0 da dc dt dx] guard digit0 frame0 subj cls];constructor;
 [exact(ArithmeticSourceBinderTrip.segment tr)|exact(ArithmeticSourceBinderTrip.body_paid tr)|
 exact(ArithmeticTypedSourceParallelFunding.beta G 384 ltac:(lia)e a b c r d i k w p tr orig basis0)|exact digit0|exact frame0]. Defined.
Definition application G b e mid stop r d h C p w s mode v q j k u z
 (o:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z):
 source G e mid stop(w 15)v q.
Proof. destruct o as [basis data0 digit0 frame0 subj cls];pose(win0:=ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 384 ltac:(lia)basis data0).
 destruct basis as [cert0 seg fund ends0 room0 code raw0 product0 origin0];constructor;assumption.
Defined.
End ArithmeticFusedHiddenSweepWindow.
Print Assumptions ArithmeticFusedHiddenSweepWindow.beta.
Print Assumptions ArithmeticFusedHiddenSweepWindow.application.
Print Assumptions ArithmeticFusedHiddenSweepWindow.run.
