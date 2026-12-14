(** At the original argument typing row, a selected variable call with a
    normal non-lambda raw operand admits its full fixed-checker read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedSymbolicVariableDepth ArithmeticDevelopedTypingReadClock ArithmeticBinderSkeletonCertified
 ArithmeticDevelopedCompactPackage ArithmeticTermTowerBounds ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticTypingRowDescent
 ArithmeticFusedOperandScene ArithmeticBinaryConstructors ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram
 ArithmeticDevelopedReadTreeWitness ArithmeticDevelopedTypingClockOffset ArithmeticSourceModelWitnesses
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticSourceStageSelection ArithmeticProjectedNormalSweeps ArithmeticProjectedNestedHistories ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms ArithmeticParallelPassBounds ArithmeticProjectedRawInput ArithmeticSourceLocations ArithmeticDevelopedReadTreeOffsetHistory ArithmeticDevelopedReadTreeTypingHistory ArithmeticDevelopedReadTreeNeutralContractum
 ArithmeticFusedPathDeclarationSortRanks ArithmeticDevelopedReadTreeNeutralApplication ArithmeticCapturedBinderRows ArithmeticTypedSourcePackets
 ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticSubstitutionCrossModel ArithmeticTypedShiftLambda ArithmeticFusedOperandBranches ArithmeticDevelopedReadTreeArgument ArithmeticDevelopedReadTreeClock
 ArithmeticDevelopedReadTreeNodes ArithmeticDevelopedReadTreeApplicationSource ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation ArithmeticDevelopedFrameBetaQueries.
Module ArithmeticDevelopedReadTreeNeutralCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation input:=ArithmeticDevelopedTypingReadClock.inputs.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation result:=ArithmeticDevelopedReadTreeWitness.result.
Local Abbreviation cap:=ArithmeticDevelopedTypingClockOffset.cap. Local Abbreviation it:=iterate.
Local Opaque iterate.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source.
Local Abbreviation stop:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation win:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation acted:=ArithmeticParallelPassBounds.acted.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation vt:=(unary TVar).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation shape:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation room:=ArithmeticDevelopedReadTreeNeutralApplication.room. Local Abbreviation loc:=ArithmeticSourceLocations.moved.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Theorem at_rows G Q K F T R b v r j n k E D A t c a U y d e mid len pass (M:=dst F T R)(u:=lam A t)
 (res:sup G Q K M F T R b v r)(state:derives G(input Q M F v r(cap Q)j n k E D u a U))
 (w:win G e mid len v)(tables:derives G(ready(stop v)pass))(bound:derives G(Le(normal_bound Q)(src mid)))
 (s:room G K v n k u(vt c)a)(hit:derives G(num K c k))(child:derives G(row K n k u a y d y))(no:derives G(Not(shape y))):
 derives G(result true K v n k u(app(vt c)a)).
Proof.
 pose(site:=and_left _ _ _ state);pose(seen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state))).
 pose(typed:=and_left _ _ _ (and_left _ _ _ seen));pose(mm:=ArithmeticFusedPathDeclarationProductRanks.normal res).
 assert(rep:derives G(nf M n u)).
 { eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ site)))|].
   intros J f V more pt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt))). }
 pose(norm:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k u a y d y
   (ArithmeticFusedPathDeclarationProductRanks.compact res)mm(ArithmeticFusedPathDeclarationProductRanks.ksize res)
   (ArithmeticFusedPathDeclarationProductRanks.paid res)child).
 pose(cut:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ site))).
 pose(depth:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed))bound).
 pose(term0:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 2 typed)bound).
 pose(us:=transitive _ _ _ _ (and_left _ _ _ (and_right _ _ _ state))(monotone 21 G _ _ bound)).
 eapply(ArithmeticDevelopedReadTreeTypingHistory.with_scoped_raw G Q K F T R b v r j n k E D u a U(src mid)_ res state bound).
 intros J f br move su sa actual;unfold u in *;rewrite ArithmeticDevelopedReadTreeWitness.result_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
 rewrite ArithmeticBinaryConstructors.binary_rename in su,actual;rewrite iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in actual.
 pose(sp:=ArithmeticDevelopedReadTreeNeutralApplication.later move s);rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in sp.
 pose proof(move _ child)as rd;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticBinaryConstructors.binary_rename in rd.
 pose(mk:=ArithmeticDevelopedReadTreeNeutralApplication.model0 _ _ _ _ _ _ _ _ sp).
 pose(eq:=ArithmeticSubstitutionCrossModel.unique J _ _ _ _ (rn f k)(lam(rn f A)(rn f t))(rn f a)br(rn f y)
   (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ actual)(original_model _ _ mk)
   (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ actual)(and_left _ _ _ rd)).
 pose(w1:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ move w).
 eapply(ArithmeticDevelopedReadTreeNeutralContractum.at_argument J _ (loc f mid)(rn f len)(rn f v)(acted f pass)(rm f K)(rm f M)(rm f M)
   (rn f n)(rn f k)(rn f A)(rn f t)(rn f c)(rn f a)br w1 ltac:(pose proof(move _ tables)as z;rewrite ArithmeticParallelPassBounds.ready_rename in z;unfold stop in z;rewrite iterate_rename in z;exact z)
   sp actual ltac:(pose proof(move _ hit)as z;unfold num,ArithmeticTypedSourcePackets.nat_value in z;rewrite ArithmeticCheckerFacts.fact_rename in z;exact z)
   su sa(move _ cut)ltac:(pose proof(move _ depth)as z;cbn[rename_formula]in z;rewrite ArithmeticProjectedNormalSweeps.source_ren in z;exact z)
   ltac:(pose proof(move _ us)as z;cbn[rename_formula]in z;rewrite ArithmeticBinaryConstructors.binary_rename,iterate_rename,ArithmeticProjectedNormalSweeps.source_ren in z;exact z)
   ltac:(pose proof(move _ term0)as z;cbn[rename_formula]in z;rewrite ArithmeticProjectedNormalSweeps.source_ren in z;exact z)
   ltac:(lift move mm conditions_rename)ltac:(lift move mm conditions_rename)).
 - pose proof(move _ norm)as ny;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in ny.
   pose(back:=symmetry _ _ _ eq);eapply ArithmeticFactTransport.transport;[|exact ny];eqs.
 - pose proof(move _ no)as ny;unfold Not in ny;cbn[rename_formula]in ny;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in ny.
   apply imp_intro;eapply imp_elim;[apply under;exact ny|eapply ArithmeticTypedShiftLambda.shape_equal;[apply under;exact eq|apply here]].
 - pose proof(move _ rep)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
Qed.
Local Lemma classified G A B C (yes:derives G(Imp A(Imp(Not B)C))):derives G(Or C(Or(Not A)B)).
Proof.
 eapply or_elim;[exact(classical G A)| |apply or_right,or_left,here].
 eapply or_elim;[exact(classical (A::G) B)|apply or_right,or_right,here|apply or_left].
 eapply imp_elim;[eapply imp_elim;[apply under,under;exact yes|apply under,here]|apply here].
Qed.
Local Lemma win_under G H e mid len v (w:win G e mid len v):win(H::G)e mid len v.
Proof. destruct w;constructor;apply under;assumption. Qed.
Local Lemma room_under G H K v n k u x a (s:room G K v n k u x a):room(H::G)K v n k u x a.
Proof. destruct s;constructor;apply under;assumption. Qed.

Theorem classify G Q K F T R b v r j n k E D A t c a U y d raw e mid len pass (M:=dst F T R)(u:=lam A t)
 (res:sup G Q K M F T R b v r)(state:derives G(input Q M F v r(cap Q)j n k E D u a U))
 (w:win G e mid len v)(tables:derives G(ready(stop v)pass))(bound:derives G(Le(normal_bound Q)(src mid)))
 (s:room G K v n k u(vt c)a)(hit:derives G(num K c k))(child:derives G(row K n k u a raw d y)):
 derives G(Or(result true K v n k u(app(vt c)a))(Or(Not(Eq raw y))(shape y))).
Proof.
 apply classified,imp_intro,imp_intro.
 pose(same:=under _ (Not(shape y)) _ (here G(Eq raw y))).
 pose(rd:=under _ (Not(shape y)) _ (under _ (Eq raw y) _ child)).
 eapply(at_rows _ Q K F T R b v r j n k E D A t c a U y d e mid len pass).
 - do 2 apply ArithmeticFusedOperandBranches.under_resources;exact res.
 - apply under,under;exact state.
 - do 2 apply win_under;exact w.
 - apply under,under;exact tables.
 - apply under,under;exact bound.
 - do 2 apply room_under;exact s.
 - apply under,under;exact hit.
 - apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ rd)| |exact(and_right _ _ _ rd)];eqs.
 - apply here.
Qed.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren.
Theorem at_original G Q K F T R b v r j n k E D A t c a W e mid len pass goal (M:=dst F T R)(u:=lam A t)
 (res:sup G Q K M F T R b v r)(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))
 (previous:derives G(ArithmeticDevelopedReadTreeClock.line Q K M F v r(cap Q)j))
 (point:derives G(input Q M F v r(cap Q)(Succ j)n k E D u(app(vt c)a)W))
 (w:win G e mid len v)(tab:derives G(ready(stop v)pass))(bound:derives G(Le(normal_bound Q)(src mid)))
 (hit:derives G(num K c k))
 (go:forall J f raw d y,mv G J f->
   derives J(row(rm f K)(rn f n)(rn f k)(lam(rn f A)(rn f t))(rn f a)raw d y)->
   derives J(Or(result true(rm f K)(rn f v)(rn f n)(rn f k)(lam(rn f A)(rn f t))(app(vt(rn f c))(rn f a)))
              (Or(Not(Eq raw y))(shape y)))->derives J(rename_formula f goal)):
 derives G goal.
Proof.
 eapply(ArithmeticDevelopedReadTreeApplicationSource.children G Q K F T R b v r j n k E D u(vt c)a W goal res fund previous point).
 intros J f U V more space lhs rhs right.
 eapply(ArithmeticDevelopedReadTreeWitness.use _ _ _ _ _ _ _ _ _ right);intros L g raw d y next receipt;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun i=>g(f i));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next).
 pose(rd:=ArithmeticDevelopedReadTreeNodes.compact _ _ _ _ _ _ _ _ _ _ receipt).
 unfold u in rd;rewrite !rename_term_comp,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticBinaryConstructors.binary_rename in rd.
 apply(go L fg raw d y both rd).
 pose(sp:=ArithmeticDevelopedReadTreeNeutralApplication.later next space);unfold u in sp;
   rewrite !rename_term_comp,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in sp.
 pose proof(next _ rhs)as pt;rewrite ArithmeticDevelopedReadTreeArgument.input_ren,ArithmeticDevelopedTypingClockOffset.cap_ren in pt.
 unfold u in pt;rewrite !rename_term_comp,!ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticBinaryConstructors.binary_rename in pt.
 pose(rs:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ both res).
 eapply(classify L(rm fg Q)(rm fg K)(rf fg F)(rn fg T)(rn fg R)(rn fg b)(rn fg v)(rr fg r)(rn fg j)
  (rn fg n)(rn fg k)(rn fg E)(rn fg D)(rn fg A)(rn fg t)(rn fg c)(rn fg a)(rn g U)y d raw
  _ (loc fg mid)(rn fg len)(acted fg pass)rs _ (ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ both w) _ _ sp _ rd).
 Unshelve.
 - assert(off:rf g(rf f F)=rf fg F).
   { unfold fg,ArithmeticTypingOffsetParameters.rename_parameters;
     rewrite (ArithmeticTypingOffsetParameters.map_parameters_compose F (rn g) (rn f)).
     exact(ArithmeticTypingOffsetParameters.map_parameters_ext F _ _ (fun x=>rename_term_comp x g f)). }
   rewrite off in pt;unfold input in pt|-*.
   match type of pt with context [ArithmeticFusedOperandScene.scene ?Q0 ?F0 ?v0 ?r0 ?n0 ?k0 ?E0 ?D0 ?u0] =>
     rewrite (ArithmeticDevelopedFrameBetaQueries.scene_ext Q0 F0 v0 r0 (rr fg r) n0 k0 E0 D0 u0
       (fun i=>rename_term_comp (r i) g f)) in pt end;exact pt.
 - pose proof(both _ tab)as q0;rewrite ArithmeticParallelPassBounds.ready_rename in q0;unfold stop in q0;rewrite iterate_rename in q0;exact q0.
 - pose proof(both _ bound)as b0;cbn[rename_formula]in b0;rewrite ArithmeticProjectedNormalSweeps.source_ren in b0;exact b0.
 - pose proof(both _ hit)as n0;unfold num,ArithmeticTypedSourcePackets.nat_value in n0;rewrite ArithmeticCheckerFacts.fact_rename in n0;exact n0.
Qed.
End ArithmeticDevelopedReadTreeNeutralCall.
Print Assumptions ArithmeticDevelopedReadTreeNeutralCall.at_original.
