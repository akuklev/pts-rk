(** At an actual copying beta, the operand-selected return uses the earlier
    typing and sweep clocks. Only a lambda retained from the body needs a
    further response when both clocks are available. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
 EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticScopedRenaming ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses
 ArithmeticDevelopedPhysicalCopyRules ArithmeticDevelopedPhysicalSourceQueries ArithmeticDevelopedPhysicalSourceClock
 ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedLowerSortReturn
 ArithmeticDevelopedCompactPackage ArithmeticDevelopedSelectedPhysicalResponse ArithmeticDevelopedTypingReadClock
 ArithmeticBinaryConstructors ArithmeticDevelopedPrefixedSpineFrame ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSelectedQueryPolicy
 ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticTypingOffsetParameters ArithmeticRankedRedexProgram ArithmeticUniformContractumSupply
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepWitness ArithmeticUniformSweepSite
 ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource.
Module ArithmeticDevelopedPhysicalCopyDispatch.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.

Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded.

Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation app:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align.

Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation mon:=ArithmeticDevelopedPhysicalQueryMotive.monitor. Local Abbreviation address:=ArithmeticDevelopedPhysicalQueryMotive.address.

Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.

Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation resp:=ArithmeticDevelopedPhysicalSourceQueries.response.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation funds:=ArithmeticDevelopedPhysicalStructuralRules.budget.

Local Abbreviation event:=ArithmeticDevelopedPhysicalCopyRules.firing.
Local Abbreviation budget:=ArithmeticDevelopedPhysicalSourceClock.budget.
Local Abbreviation line:=ArithmeticDevelopedTypingReadClock.line.
Definition answer X Z P (w:fs) K Y a D p (s r:fs) mark:=
 resp X Z P w K Y(address(s 1)a)D p(s 1)(w 4)(w 5)(phys s)(tag s)(r 9)mark.
Lemma answer_ren X Z P w K Y a D p s r mark f:
 rename_formula f(answer X Z P w K Y a D p s r mark)=
 answer(rx f X)(rn f Z)(rp f P)(rr f w)(rm f K)(rm f Y)(rr f a)(rn f D)(rr f p)(rr f s)(rr f r)(rn f mark).
Proof.
 unfold answer,phys,tag;rewrite ArithmeticDevelopedPhysicalSourceQueries.response_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren.
 apply ArithmeticDevelopedPhysicalSourceQueries.response_ext;[reflexivity|intros [|i];reflexivity|reflexivity].
Qed.
Local Lemma selected_imp G A B C
 (go:forall J f,ext G J f->derives J(Not(rename_formula f A))->derives J(rename_formula f B)->derives J(rename_formula f C)):
 derives G(Imp(Not A)(Imp B C)).
Proof.
 apply imp_intro,imp_intro;rewrite <-(ArithmeticScopedRenaming.identity C);eapply go.
 - intros U u;rewrite ArithmeticScopedRenaming.identity;apply under,under;exact u.
 - rewrite ArithmeticScopedRenaming.identity;apply under,here.
 - rewrite ArithmeticScopedRenaming.identity;apply here.
Qed.
Theorem at_firing G X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol
 (M:=dst F T R)(Q:=obs X)(body:=shape true(r 3))(fired:=shape true(r 9))(out:=answer X Z P w K M a D p s r mark)
 (ev:event G X Z P w K M a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol)
 (bank:budget G(clocked R0 Pol)p d v Q)(previous:derives G(line Q K M F v ctrl(normal_bound Q)(normal_bound Q)))
 (retained:derives G(Imp body(Imp fired out))):derives G out.
Proof.
 assert(selected:derives G(Imp(Not body)(Imp fired out))).
 { apply selected_imp;intros J f more no yes;unfold out,body,fired in *;rewrite answer_ren.
   rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no,yes.
   eapply(ArithmeticDevelopedSelectedPhysicalResponse.all_entries (F:=rf f F)(T:=rn f T)(R:=rn f R)(ArithmeticDevelopedPhysicalCopyRules.later ev more) (ArithmeticDevelopedPhysicalSourceClock.later more bank));[lift more previous ArithmeticDevelopedTypingReadClock.line_ren|exact no|exact yes]. }
 eapply or_elim;[exact(classical G fired)| |].
 - eapply or_elim;[exact(classical (fired::G) body)| |].
   + eapply imp_elim;[eapply imp_elim;[apply under,under;exact retained|apply here]|apply under,here].
   + eapply imp_elim;[eapply imp_elim;[apply under,under;exact selected|apply here]|apply under,here].
 - apply ArithmeticDevelopedPhysicalSourceQueries.absent,here.
Qed.
Local Lemma budget_under G H A p d v Q (bank:budget G A p d v Q):budget(H::G) A p d v Q.
Proof.
 destruct bank as [e mid len pass win bd time tab small];destruct win.
 refine(ArithmeticDevelopedPhysicalSourceClock.Budget e mid len pass _ _ _ _ _);[constructor| | | |];apply under;assumption.
Qed.
Theorem copy G X0 Z0 P0 w0 K0 Y0 a0 D0 I U V C oh th F T R b v ctrl
 p q d kind s r F0 Copy mark flag R0 Pol
 (e:=env p)(X:=sx e X0)(Z:=subst_term e Z0)(P:=sp e P0)(w:=ss e w0)(K:=subst_parameters e K0)(Y:=subst_parameters e Y0)(a:=ss e a0)(D:=subst_term e D0)
 (base:=clocked R0 Pol)(A:=mon base X0 Z0 P0 w0 K0 Y0 a0 D0(w0 3)(w0 4)(w0 5))
 (acct:funds G X Z P w I U D V C oh th K Y(a 1)F T R b v ctrl)(money:derives G(funded v K))(prior0:ArithmeticDevelopedLowerSortReturn.witness G(dst F T R)(w 7))
 (view:site G A p q d(app kind)s(r 9))(es:derives G(edges q kind s r))(rec:derives G(call A p d kind s r))
 (fr:frame G p kind s d r F0)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy mark flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (done:derives G(ArithmeticUniformSweepWitness.transition base p(s 1)(phys s)(tag s)(s 10)Zero(r 9)mark flag))

 (same:Y=dst F T R)(bank:budget G base p d v(obs X))
 (previous:derives G(line(obs X)K(dst F T R)F v ctrl(normal_bound(obs X))(normal_bound(obs X))))
 (J:=Eq(s 1)(w 3)::G)
 (retained:event J X Z P w K(dst F T R)a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol->
 derives J(Imp(shape true(r 3))(Imp(shape true(r 9))(answer X Z P w K(dst F T R)a D p s r mark)))):
 derives G(ArithmeticUniformSweepWitness.transition A p(s 1)(phys s)(tag s)(s 10)Zero(r 9)mark flag).
Proof.
 apply(ArithmeticDevelopedPhysicalCopyRules.copy_using G X0 Z0 P0 w0 K0 Y0 a0 D0 I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol acct money prior0 view es rec fr align cp post done).
 change(event J X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol->derives J(answer X Z P w K Y a D p s r mark)).
 rewrite same;intro ev;eapply(at_firing J X Z P w K a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol ev (budget_under _ _ _ _ _ _ _ bank));[apply under;exact previous|exact(retained ev)].
Qed.
End ArithmeticDevelopedPhysicalCopyDispatch.
Print Assumptions ArithmeticDevelopedPhysicalCopyDispatch.at_firing.
Print Assumptions ArithmeticDevelopedPhysicalCopyDispatch.copy.
