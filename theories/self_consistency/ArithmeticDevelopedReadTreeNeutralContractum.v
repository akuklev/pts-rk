(** A selected lambda applied to a normal non-lambda raw argument finishes
    its second substitution with an actual zero-length history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTypedSourcePackets
 ArithmeticTermTowerBounds ArithmeticSourceLocations ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticProjectedRawInput ArithmeticParallelPassBounds
 ArithmeticDevelopedReadTreeOffsetHistory ArithmeticDevelopedProjectedHistory ArithmeticDevelopedReadTreeHeadBeta ArithmeticDevelopedCompactPackage
 ArithmeticDevelopedReadTreeBudget ArithmeticDevelopedReadTreeNeutralApplication ArithmeticDevelopedReadTreeWitness ArithmeticArgumentPruning ArithmeticCallBounds
 ArithmeticDigitBounds ArithmeticSubstitutionConstructors ArithmeticModelCarrier ArithmeticDevelopedReadTreeScope ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticProjectedNormalSweeps
 ArithmeticProjectedNestedHistories ArithmeticTypedEnvironmentSyntax ArithmeticNormalHistoryConstructors ArithmeticDevelopedNeutralSubstitutionNormal
 ArithmeticDevelopedReadTreeContractumStart ArithmeticDevelopedReadTreeContractumRead ArithmeticFusedZeroHead.
Module ArithmeticDevelopedReadTreeNeutralContractum.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation it:=iterate. Local Opaque iterate. Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation seed:=ArithmeticSourceLocations.digit. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation start:=ArithmeticProjectedSweepWindow.start_value. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value.
Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation paid:=ArithmeticDevelopedCompactPackage.funded. Local Abbreviation room:=ArithmeticDevelopedReadTreeNeutralApplication.room.
Local Abbreviation base:=ArithmeticDevelopedReadTreeBudget.base. Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation vt:=(unary TVar).
Local Abbreviation sub K k u t y:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;y]).
Local Abbreviation scope K n t:=(fact(syntax_table K)(Succ(syntax_bound K))Scope[n;t]).
Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result. Local Abbreviation fits:=ArithmeticDevelopedReadTreeBudget.fits.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation loc:=ArithmeticSourceLocations.moved. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation nonlambda t:=(Not(ArithmeticTypedEnvironmentSyntax.lambda t)).
Local Ltac price m h:=let v:=fresh in pose proof(m _ h)as v;cbn[rename_formula rename_term]in v;rewrite iterate_rename in v;exact v.

Local Ltac table_up m h:=let z:=fresh in pose proof(m _ h)as z;rewrite ArithmeticParallelPassBounds.ready_rename in z;unfold dst in z;rewrite iterate_rename in z;exact z.
Local Ltac number_up m h:=let z:=fresh in pose proof(m _ h)as z;unfold num,ArithmeticTypedSourcePackets.nat_value in z;rewrite fact_rename in z;exact z.
Local Ltac depth_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite ArithmeticProjectedNormalSweeps.source_ren in z;exact z.
Local Ltac lambda_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.

Lemma singleton G e mid len v pass n raw (w:win G e mid len v)(initial:derives G(Le(Add n raw)(start mid))):
 derives G(trace(dst v)pass n raw Zero raw raw).
Proof.
 pose(end0:=transitive _ _ _ _ initial(ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w)).
 apply and_intro;[apply ArithmeticNormalHistoryConstructors.singleton|exact end0].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact end0|]].
 eapply transitive;[apply ArithmeticParallelPassBounds.source_region|].
 exact(ArithmeticCallBounds.call_field G Context (repeat (ArithmeticParallelPassBounds.region(dst v)) 3) 0).
Qed.

Theorem at_value G e mid len v pass K N P n k A b c a br raw (u:=lam A b)
 (w:win G e mid len v)(tables:derives G(ready(dst v)pass))(space:room G K v n k u(vt c)a)
 (arg:val G(it 277(seed mid))n k u a br)(body:val G(it 351(seed mid))n Zero br b raw)
 (hit:derives G(num K c k))(original:sc G n u)(nn:derives G(Le n(src mid)))(uu:derives G(Le u(it 277(seed mid))))
 (bs:derives G(Le br(it 351(seed mid))))(initial:derives G(Le(Add n raw)(start mid)))
 (mn:derives G(conditions N))(mp:derives G(conditions P))(normal:derives G(nf N n br))(no:derives G(nonlambda br))
 (bt:derives G(nf P(Succ n)b)):derives G(result true K v n k u(app(vt c)a)).
Proof.
 assert(depth:derives G(Le n(it 351(seed mid))))by(eapply transitive;[exact nn|apply(height_monotone 256 351);lia]).
 assert(size:derives G(Le b(it 351(seed mid)))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|].
   eapply transitive;[exact uu|apply(height_monotone 277 351);lia]. }
 eapply(ArithmeticDevelopedNeutralSubstitutionNormal.at_value G P N (it 351(seed mid)) n Zero br b raw _ mp mn normal bt no(zero _ _)
    depth size(ArithmeticDevelopedReadTreeContractumStart.body_scope _ _ _ _ original)body).
 intros J f C more mc norm;unfold u in *;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose(src0:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more arg).
 pose(src1:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more body).
 rewrite iterate_rename,ArithmeticBinaryConstructors.binary_rename in src0;rewrite iterate_rename in src1.
 pose(st:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more original);rewrite ArithmeticBinaryConstructors.binary_rename in st.
 pose(sp:=ArithmeticDevelopedReadTreeNeutralApplication.later more space);rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in sp.
 pose proof(more _ initial)as begin0;cbn[rename_formula rename_term]in begin0;unfold start in begin0;rewrite iterate_rename in begin0.
 eapply(ArithmeticDevelopedReadTreeContractumRead.terminal J _ (loc f mid)(rn f len)(rn f v)(act f pass)(rm f K)C
   (rn f n)(rn f k)(rn f A)(rn f b)(rn f c)(rn f a)(rn f br)(rn f raw)Zero(rn f raw)(rn f raw)w1 ltac:(table_up more tables) sp src0 src1 ltac:(number_up more hit) st
   ltac:(depth_up more nn) ltac:(lambda_up more uu) ltac:(price more bs) begin0
   (singleton _ _ _ _ _ _ _ _ w1 begin0) mc norm).
Qed.
Theorem at_argument G e mid len v pass K N P n k A b c a br (u:=lam A b)
 (w:win G e mid len v)(tables:derives G(ready(dst v)pass))(space:room G K v n k u(vt c)a)
 (arg:val G(it 277(seed mid))n k u a br)(hit:derives G(num K c k))
 (original:sc G n u)(arg_scope:sc G(Succ n)a)(cut:derives G(Le k n))(nn:derives G(Le n(src mid)))
 (uu:derives G(Le u(it 277(seed mid))))(aa:derives G(Le a(src mid)))
 (mn:derives G(conditions N))(mp:derives G(conditions P))(normal:derives G(nf N n br))(no:derives G(nonlambda br))
 (op:derives G(nf P n u)):derives G(result true K v n k u(app(vt c)a)).
Proof.
 pose(bt:=ArithmeticFusedZeroHead.second G P ArithmeticBinaryConstructors.LamNode n A b mp op).
 eapply(ArithmeticDevelopedReadTreeContractumStart.at_argument G(seed mid)n k A b a br _ arg original arg_scope cut nn uu aa).
 intros J f raw more body bs size initial;unfold u in *;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ more w).
 pose(src0:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f more arg);rewrite iterate_rename,ArithmeticBinaryConstructors.binary_rename in src0.
 pose(st:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more original);rewrite ArithmeticBinaryConstructors.binary_rename in st.
 pose(sp:=ArithmeticDevelopedReadTreeNeutralApplication.later more space);rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in sp.
 eapply(at_value J _ (loc f mid)(rn f len)(rn f v)(act f pass)(rm f K)(rm f N)(rm f P)
   (rn f n)(rn f k)(rn f A)(rn f b)(rn f c)(rn f a)(rn f br)raw w1 ltac:(table_up more tables) sp src0 body ltac:(number_up more hit) st
   ltac:(depth_up more nn) ltac:(lambda_up more uu) bs initial).
 - lift more mn conditions_rename.
 - lift more mp conditions_rename.
 - lift more normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - pose proof(more _ no)as n0;unfold nonlambda,Not in n0;cbn[rename_formula]in n0;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in n0;exact n0.
 - lift more bt ArithmeticHereditaryNormalSyntax.normal_rename.
Qed.
End ArithmeticDevelopedReadTreeNeutralContractum.
Print Assumptions ArithmeticDevelopedReadTreeNeutralContractum.at_argument.
