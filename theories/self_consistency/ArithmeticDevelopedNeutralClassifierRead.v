(** Normality is checked in a model large enough for the source body. The
    diagonal read of the actual substitution uses the original raw budget. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories
 ArithmeticProjectedNormalInputs ArithmeticModelCarrier ArithmeticTypedSourceTransfer ArithmeticTermTowerBounds ArithmeticFusedZeroSelection
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDevelopedNeutralSubstitutionNormal ArithmeticDevelopedGapPrice
 ArithmeticProjectedSweepWindow ArithmeticDevelopedProjectedHistory ArithmeticDevelopedCompactPackage ArithmeticDevelopedPhysicalOperandPredecessor.
Module ArithmeticDevelopedNeutralClassifierRead.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation shape:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation value:=ArithmeticProjectedRawInput.value. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation box:=ArithmeticProjectedNormalInputs.box.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation it:=iterate. Local Opaque iterate.

Lemma normal G P B n u t raw goal (modelP:derives G(conditions P))(nu:derives G(nf P n u))(nt:derives G(nf P(Succ n)t))
 (no:derives G(Not(shape u)))(orig:value G B n Zero u t raw)
 (go:forall J f N,mv G J f->derives J(conditions N)->derives J(nf N(rn f n)(rn f raw))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 pose(W:=sum[B;n;t;box P(Succ n)t]).
 assert(bw:derives G(Le B W))by(unfold W;ArithmeticFusedZeroSelection.pick).
 assert(nw:derives G(Le n W))by(unfold W;ArithmeticFusedZeroSelection.pick).
 assert(tw:derives G(Le t W))by(unfold W;ArithmeticFusedZeroSelection.pick).
 assert(sx:derives G(Le(box P(Succ n)t)W))by(unfold W;ArithmeticFusedZeroSelection.pick).
 eapply(ArithmeticProjectedRawInput.fresh G(it 153 W)goal);intros J f R more table;rewrite iterate_rename in table.
 pose(v1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more orig).
 pose(P1:=rm f P). pose(W1:=rn f W).
 assert(m1:derives J(conditions P1))by(lift more modelP conditions_rename).
 assert(n1:derives J(nf P1(Succ(rn f n))(rn f t)))by(lift more nt ArithmeticHereditaryNormalSyntax.normal_rename).
 assert(room:derives J(Le(box P1(Succ(rn f n))(rn f t))(it 153 W1))).
 { pose proof(more _ sx)as h;cbn[rename_formula]in h;rewrite ArithmeticProjectedNormalInputs.box_ren in h.
   apply(transitive _ _ _ _ h(increasing 153 _ _)). }
 pose(scope:=ArithmeticProjectedNormalInputs.from_normal J P1(Succ(rn f n))(rn f t)(it 153 W1)R(ArithmeticTypedSourceTransfer.joint _ _ m1)n1 table room).
 pose(cap:=monotone 153 _ _ _ (more _ bw)).
 assert(wide:value J W1(rn f n)Zero(rn f u)(rn f t)(rn f raw)).
 { eapply(ArithmeticProjectedRawInput.Value _ _ _ _ _ _ _ R table).
   - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ cap(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ v1)table(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ v1)).
   - exact(ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ v1).
   - exact(transitive _ _ _ _ (ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ v1)cap). }
 assert(still:derives J(Not(shape(rn f u)))).
 { pose proof(more _ no)as h;change (derives J(Not(rename_formula f(shape u))))in h;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in h;exact h. }
 eapply(ArithmeticDevelopedNeutralSubstitutionNormal.at_value J P1 P1 W1(rn f n)Zero(rn f u)(rn f t)(rn f raw)_ m1 m1
  ltac:(lift more nu ArithmeticHereditaryNormalSyntax.normal_rename)n1 still(zero _ _)(more _ nw)(more _ tw)scope wide).
 intros L g N next mn norm;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in norm.
 exact(go L _ N(ArithmeticSourceStageSelection.compose _ _ _ _ _ more next)mn norm).
Qed.

Theorem observed G K P e mid len v n u t raw (modelP:derives G(conditions P))(nu:derives G(nf P n u))
 (nt:derives G(nf P(Succ n)t))(no:derives G(Not(shape u)))(orig:value G(src mid)n Zero u t raw)
 (depth:derives G(Le n(src mid)))(window:ArithmeticProjectedSweepWindow.paid G e mid len v)
 (mk:derives G(conditions K))(cash:derives G(ArithmeticDevelopedCompactPackage.funded v K)):
 derives G(ArithmeticDevelopedPhysicalOperandPredecessor.observed K n u t raw).
Proof.
 assert(cost:derives G(Le(it 306(src mid))(it 850 v))).
 { assert(eq:it 306(src mid)=it 130(start mid))by(unfold src,start;rewrite <-!iterate_add;reflexivity).
   rewrite eq;eapply transitive;[apply(monotone 130);exact(ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ window)|].
   unfold dst;rewrite <-iterate_add;apply height_monotone;lia. }
 eapply(normal G P(src mid)n u t raw _ modelP nu nt no orig);intros J f N more modelN result.
 rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
 eapply(ArithmeticDevelopedGapPrice.fixed J(rm f K)N(rn f(src mid))(rn f n)Zero(rn f u)(rn f t)(rn f raw)
   _ ltac:(lift more mk conditions_rename)modelN result).
 - pose proof(more _ (transitive _ _ _ _ cost(and_left _ _ _ cash)))as h;cbn[rename_formula]in h;rewrite iterate_rename in h;exact h.
 - pose proof(more _ (transitive _ _ _ _ cost(and_right _ _ _ cash)))as h;cbn[rename_formula]in h;rewrite iterate_rename in h;exact h.
 - exact(more _ depth).
 - exact(ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more orig).
 - intros L g d next row;rewrite ArithmeticDevelopedPhysicalOperandPredecessor.observed_ren.
   exact(ArithmeticDevelopedPhysicalOperandPredecessor.pack _ _ _ _ _ _ _ _ row).
Qed.
End ArithmeticDevelopedNeutralClassifierRead.
Print Assumptions ArithmeticDevelopedNeutralClassifierRead.observed.
