(** The physical beta rule for registered sources, with the earlier
    application in its original operator exposed at the outstanding case. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
 EAProofTactics ArithmeticBinaryConstructors ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticCallBounds
 ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticContextInsertionSyntax ArithmeticDevelopedCompactPackage ArithmeticDevelopedDeclarationLink
 ArithmeticDevelopedEndpointPriceQuery ArithmeticDevelopedFiringDecrease ArithmeticDevelopedLowerSortReturn
 ArithmeticDevelopedPhysicalApplicationOrigin ArithmeticDevelopedPhysicalQueryApplication
 ArithmeticDevelopedPhysicalQueryLeaves ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalSourceQueries
 ArithmeticDevelopedPhysicalStructuralRules ArithmeticDevelopedPrefixedSpineFrame ArithmeticDevelopedRegisteredBeta
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedSelectedBetaQueries
 ArithmeticDevelopedSweepPriceQuery ArithmeticEquality ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyRootedDeadline ArithmeticFusedOperandBranches
 ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSymbolicOffsetRoot
 ArithmeticHereditaryNormalSetup ArithmeticLiftedPassBeta ArithmeticLiftedPassEdges ArithmeticLiftedPassInvariant
 ArithmeticLiftedPassProgram ArithmeticLiftedPassStorage ArithmeticLocalAssignments ArithmeticLogicalDeductions
 ArithmeticOffsetSubstitutionSetup ArithmeticOrderDeductions ArithmeticQuantifierBlocks ArithmeticRankedRedexProgram
 ArithmeticScopedRenaming ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters
 ArithmeticUniformContractumSupply ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite ArithmeticUniformSweepWitness ArithmeticWitnessAssignments
 ElementaryArithmetic ElementaryArithmeticSyntax StructuralCodes.
Module ArithmeticDevelopedPhysicalCopyRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.

Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded.

Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation app:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation aligned:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields. Local Abbreviation label:=ArithmeticLiftedPassProgram.function_label.
Local Abbreviation both:=ArithmeticDevelopedSelectedBetaQueries.both.

Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation mon:=ArithmeticDevelopedPhysicalQueryMotive.monitor. Local Abbreviation address:=ArithmeticDevelopedPhysicalQueryMotive.address.

Local Abbreviation entry:=ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.

Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation resp:=ArithmeticDevelopedPhysicalSourceQueries.response.
Local Abbreviation phys:=ArithmeticUniformSweepBetaSource.app.
Local Abbreviation tag:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation funds:=ArithmeticDevelopedPhysicalStructuralRules.budget.
Local Abbreviation track:=ArithmeticDevelopedRegisteredChildren.track.
Record firing G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol:Type:=Firing {
 account:funds G X Z P w I U D V C oh th K Y(a 1)F T R b v ctrl;
 depth:derives G(Eq(s 1)(w 3)); cash:derives G(funded v K);
 prior:ArithmeticDevelopedLowerSortReturn.witness G(dst F T R)(w 7);
 physical_site:site G(clocked R0 Pol)p q d(app kind)s(r 9);
 call_edges:derives G(edges q kind s r); children:derives G(call(clocked R0 Pol)p d kind s r);
 physical_frame:frame G p kind s d r F0; alignment:derives G(aligned s r);
 signed_copy:derives G(cert(worker p s r d)Copy mark flag); contractum:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag);
 operator_answer:derives G(resp X Z P w K Y(address(s 1)a)D p(s 1)(w 4)(w 5)(s 2)(s 4)(lam(r 2)(r 3))(r 4));
 argument_answer:derives G(resp X Z P w K Y(address(s 1)a)D p(s 1)(w 4)(w 5)(s 3)(s 5)(r 6)(r 7)) }.
Lemma later G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol
 (event:firing G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol)
 J f (move:ext G J f):
 firing J(rx f X)(rn f Z)(rp f P)(rr f w)(rm f K)(rm f Y)(rr f a)(rn f D)(rn f I)(rn f U)(rn f V)(rn f C)(rn f oh)(rn f th)
 (rf f F)(rn f T)(rn f R)(rn f b)(rn f v)(rr f ctrl)(rr f p)(rr f q)(rn f d)kind(rr f s)(rr f r)(rp f F0)(rn f Copy)(rn f mark)(rn f flag)R0 Pol.
Proof.
 destruct event as [[grant ready root decl res paid place my]lev money ih site0 es kids fr align cp post lhs rhs].
 constructor.
 - constructor.
   + lift move grant ArithmeticDevelopedFiringDecrease.facts_ren.
   + lift move ready ArithmeticSelectedStampLeaves.ready_ren.
   + exact(move _ root).
   + lift move decl ArithmeticDevelopedDeclarationLink.declared_ren.
   + exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ move res).
   + lift move paid ArithmeticFusedOperandStamp.row_ren.
   + lift move place ArithmeticFusedOperandScene.scene_ren.
   + lift move my ArithmeticTypedSourceTransfer.models_rename.
 - exact(move _ lev).
 - lift move money ArithmeticDevelopedCompactPackage.funded_ren.
 - exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ move ih).
 - exact(ArithmeticUniformSweepSite.lift _ _ _ _ _ _ _ _ _ _ move site0).
 - lift move es ArithmeticLiftedPassEdges.call_edges_ren.
 - lift move kids ArithmeticLiftedPassEdges.call_ren.
 - exact(ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ move fr).
 - exact(move _ align).
 - pose proof(move _ cp)as c;rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren,(ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren _ _ _ _ _))in c;exact c.
 - lift move post ArithmeticUniformSweepBeta.post_ren.
 - pose proof(move _ lhs)as child;rewrite ArithmeticDevelopedPhysicalSourceQueries.response_ren,ArithmeticBinaryConstructors.binary_rename in child.
   rewrite(ArithmeticDevelopedPhysicalSourceQueries.response_ext _ _ _ (rr f w) (rr f w) _ _ (rr f(address(s 1)a)) (address((rr f s)1)(rr f a)) _ _ _ _ _ _ _ _ _ _ ltac:(reflexivity) ltac:(intros [|i];reflexivity) ltac:(reflexivity))in child;exact child.
 - pose proof(move _ rhs)as child;rewrite ArithmeticDevelopedPhysicalSourceQueries.response_ren in child.
   rewrite(ArithmeticDevelopedPhysicalSourceQueries.response_ext _ _ _ (rr f w) (rr f w) _ _ (rr f(address(s 1)a)) (address((rr f s)1)(rr f a)) _ _ _ _ _ _ _ _ _ _ ltac:(reflexivity) ltac:(intros [|i];reflexivity) ltac:(reflexivity))in child;exact child.
Qed.
Arguments later {G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol} _ {J f} _.
Lemma split_source G t B
 (single:forall J f,ext G J f->derives J(Not(shape false(rn f t)))->derives J(rename_formula f B))
 (application:forall J f fn x,ext G J f->derives J(Eq(rn f t)(binary TApp fn x))->derives J(Not(shape false fn))->derives J(rename_formula f B))
 (nested:forall J f fn x,ext G J f->derives J(Eq(rn f t)(binary TApp fn x))->derives J(shape false fn)->derives J(rename_formula f B)):
 derives G B.
Proof.
 pose(hd:=shape false t).
 eapply or_elim;[exact(classical G hd)| |].
 - eapply(ArithmeticDevelopedRegisteredLeaf.split_head (hd::G) false t B(here G hd)).
   intros J f fn x more eq0;pose(move:=fun A(d:derives G A)=>more A(under G hd A d)).
   eapply or_elim;[exact(classical J(shape false fn))| |].
   + eapply(nested _ f fn x);[intros A v;apply under,move;exact v|apply under;exact eq0|apply here].
   + eapply(application _ f fn x);[intros A v;apply under,move;exact v|apply under;exact eq0|apply here].
 - rewrite <-(ArithmeticScopedRenaming.identity B).
   apply(single (Not hd::G)(fun i=>i)).
   + intros A v;rewrite ArithmeticScopedRenaming.identity;apply under;exact v.
   + rewrite ArithmeticClauseRenaming.term_identity;apply here.
Qed.
Definition result X K Y (a:fs) D p (w s r:fs) mark W:=both(obs X)K Y(Succ(s 1))(a 1)D p(s 1)(w 4)(w 5)W(phys s)(tag s)(r 9)mark.
Lemma result_ren X K Y a D p w s r mark W f:
 rename_formula f(result X K Y a D p w s r mark W)=
 result(rx f X)(rm f K)(rm f Y)(rr f a)(rn f D)(rr f p)(rr f w)(rr f s)(rr f r)(rn f mark)(rn f W).
Proof. unfold result,both;cbn[rename_formula];rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticDevelopedEndpointPriceQuery.query_ren,!ArithmeticCallSyntax.pair_rename.
 unfold phys,tag;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren;reflexivity. Qed.
Lemma addr_reg_ren X Z P w a n t l u m W g h f:
 rename_formula f(entry X Z P w(address n a)t l u m W g h)=
 entry(rx f X)(rn f Z)(rp f P)(rr f w)(address(rn f n)(rr f a))(rn f t)(rn f l)(rn f u)(rn f m)(rn f W)(rn f g)(rn f h).
Proof. unfold entry;rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren;reflexivity. Qed.
(** A bounded test on the original syntax. Both fields are bounded by their parent code. *)
Definition spine_point t fn x:=And(Eq t(binary TApp fn x))(shape false fn).
Definition applied_operator t:=ArithmeticBoundedQuantifierBlocks.exists_block 2 t
 (spine_point(ArithmeticClauseFormula.up 2 t)(Var 1)(Var 0)).
Lemma applied_ren t f:rename_formula f(applied_operator t)=applied_operator(rn f t).
Proof. unfold applied_operator;rewrite ArithmeticBoundedClauseSyntax.block_rename;unfold spine_point;cbn[rename_formula];
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma applied_at G t fn x (eq0:derives G(Eq t(binary TApp fn x)))(nested:derives G(shape false fn)):derives G(applied_operator t).
Proof.
 unfold applied_operator;eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>x|_=>fn end)).
 - intros [|[|j]] small;try lia;eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact eq0|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|apply symmetry;exact eq0|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
 - unfold spine_point;cbn[subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,ArithmeticLocalAssignments.assign_up,ArithmeticFusedOccurrenceCopyHead.shape_sub;exact(and_intro _ _ _ eq0 nested).
Qed.
Lemma expose G t A (nested:derives G(applied_operator t))
 (go:forall J f fn x,ext G J f->derives J(Eq(rn f t)(binary TApp fn x))->derives J(shape false fn)->derives J(rename_formula f A)):derives G A.
Proof.
 unfold applied_operator in nested;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact nested].
 unfold ArithmeticQuantifierBlocks.raise;eapply(go _ (fun i=>2+i)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|eapply and_left;apply here|eapply and_right;apply here].
Qed.
Section Point.
Context {G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (ev:firing G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Local Abbreviation addr:=(address(s 1)a).
Local Abbreviation outcome W:=(both(obs X)K Y(Succ(s 1))(a 1)D p(s 1)(w 4)(w 5)W(phys s)(tag s)(r 9)mark).
Lemma original_leaf t l u m W g h (node:derives G(entry X Z P w addr t l u m W g h))
 (at_input:track G p(addr 4)u m(s 1)(phys s)(tag s))(leaf:derives G(Not(shape false t))):derives G(outcome W).
Proof.
 destruct ev as [[grant ready root decl res paid place my]lev money ih site0 es kids fr align cp post lhs rhs].
 pose(store:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled site0)).
 pose(supplied:=ArithmeticUniformSweepSite.supplied0 site0).
 pose(raw:=ArithmeticDevelopedRegisteredBeta.raw_table G p q store(and_left _ _ _ (and_right _ _ _ supplied))).
 pose(ch:=ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ kids).
 pose(real:=ArithmeticLiftedPassBeta.install_beta G p q kind s d r F0 Copy mark flag store es fr cp post(ArithmeticUniformSweepSite.parent site0)(and_left _ _ _ ch)(and_right _ _ _ ch)).
 destruct at_input as [[first last]trace].
 refine(ArithmeticDevelopedPhysicalQueryLeaves.at_leaf G X Z P w I U D V C oh th addr p(s 1)t W l u m g h(phys s)(tag s)(grid p)(r 9)mark K F T R b v ctrl(w 4)D(w 5)Y
 grant lev node first last trace leaf _ real raw(and_left _ _ _ supplied)ready root decl res paid _ my).
 - do 3 eapply and_right;exact store.
 - eapply ArithmeticDevelopedPhysicalStructuralRules.depth_at;[apply symmetry;exact lev|exact place].
Qed.
Lemma variable_operator fn x l u m W g h (node:derives G(entry X Z P w addr(binary TApp fn x)l u m W g h))
 (at_input:track G p(addr 4)u m(s 1)(phys s)(tag s))(leaf:derives G(Not(shape false fn))):derives G(outcome W).
Proof.
 destruct ev as [[grant ready root decl res paid place my]lev money ih site0 es kids fr align cp post lhs rhs].
 destruct at_input as [[first last]trace].
 refine(ArithmeticDevelopedPhysicalQueryApplication.from_responses G X Z P w K Y a D I U V C oh th F T R b v ctrl fn x W p q d kind s r F0 Copy mark flag R0 Pol l u m g h
 grant lev ready root decl node first last trace leaf res paid _ money my ih site0 es kids fr align cp post lhs rhs).
 eapply ArithmeticDevelopedPhysicalStructuralRules.depth_at;[apply symmetry;exact lev|exact place].
Qed.
End Point.
Section Registered.
Context {G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (ev:firing G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Local Abbreviation addr:=(address(s 1)a).
Local Abbreviation outcome W:=(both(obs X)K Y(Succ(s 1))(a 1)D p(s 1)(w 4)(w 5)W(phys s)(tag s)(r 9)mark).
Theorem at_entry t l u m W g h (node:derives G(entry X Z P w addr t l u m W g h))
 (at_input:track G p(addr 4)u m(s 1)(phys s)(tag s))
 (nested:forall J f fn x,ext G J f->derives J(Eq(rn f t)(binary TApp fn x))->derives J(shape false fn)->
 derives J(rename_formula f(result X K Y a D p w s r mark W))):
 derives G(result X K Y a D p w s r mark W).
Proof.
 eapply(split_source G t);[| |exact nested].
 - intros J f move leaf;rewrite result_ren.
   pose(event:=later ev move).
   pose proof(move _ node)as receipt;rewrite addr_reg_ren in receipt.
   pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move at_input)as trace.
   unfold phys,tag in trace;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in trace.
   exact(original_leaf event _ _ _ _ _ _ _ receipt trace leaf).
 - intros J f fn x move eq0 leaf;rewrite result_ren.
   pose(event:=later ev move).
   pose proof(move _ node)as receipt;rewrite addr_reg_ren in receipt.
   pose(original:=ArithmeticDevelopedPhysicalApplicationOrigin.subject_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ eq0 receipt).
   pose proof(ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ move at_input)as trace.
   unfold phys,tag in trace;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in trace.
   exact(variable_operator event _ _ _ _ _ _ _ _ original trace leaf).
Qed.
End Registered.
Definition remaining G X Z P w K Y (a:fs) D p (s r:fs) mark:=forall J f t l u m W g h,ext G J f->
 derives J(entry(rx f X)(rn f Z)(rp f P)(rr f w)(address(rn f(s 1))(rr f a))t l u m W g h)->
 track J(rr f p)(rn f(a 4))u m(rn f(s 1))(phys(rr f s))(tag(rr f s))->
 derives J(Imp(applied_operator t)(Imp(shape true(rn f(r 9)))
 (result(rx f X)(rm f K)(rm f Y)(rr f a)(rn f D)(rr f p)(rr f w)(rr f s)(rr f r)(rn f mark)W))).
Section Response.
Context {G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol}
 (ev:firing G X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
Local Abbreviation addr:=(address(s 1)a).
Local Abbreviation outcome W:=(both(obs X)K Y(Succ(s 1))(a 1)D p(s 1)(w 4)(w 5)W(phys s)(tag s)(r 9)mark).
Theorem answers
 (higher:remaining G X Z P w K Y a D p s r mark):
 derives G(resp X Z P w K Y addr D p(s 1)(w 4)(w 5)(phys s)(tag s)(r 9)mark).
Proof.
 apply ArithmeticDevelopedPhysicalSourceQueries.introduce;intros J f t l u m W g h move node first last trace.
 unfold phys,tag in last,trace|-*;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticDevelopedPrefixedSpineFrame.tag_ren in last,trace|-*.
 pose(event:=later ev move).
 assert(path0:track J(rr f p)(rn f(a 4))u m(rn f(s 1))(phys(rr f s))(tag(rr f s)))by exact(first,last,trace).
 pose(due:=higher J f t l u m W g h move node path0).
 eapply(at_entry event t l u m W g h node path0).
 intros H j fn x m2 eq0 old.
 pose proof(m2 _ due)as pay;cbn[rename_formula]in pay;rewrite applied_ren,ArithmeticFusedOccurrenceCopyHead.shape_ren in pay.
 pose(use:=imp_elim _ _ _ pay(applied_at H(rn j t)fn x eq0 old)).
 eapply or_elim;[exact(classical H(shape true(rn j(rn f(r 9)))))| |].
 - eapply imp_elim;[apply under;exact use|apply here].
 - rewrite result_ren;apply ArithmeticDevelopedSelectedBetaQueries.absent,here.
Qed.
End Response.
Theorem copy_using G X0 Z0 P0 w0 K0 Y0 a0 D0 I U V C oh th F T R b v ctrl
 p q d kind s r F0 Copy mark flag R0 Pol
 (e:=env p)(X:=sx e X0)(Z:=subst_term e Z0)(P:=sp e P0)(w:=ss e w0)(K:=subst_parameters e K0)(Y:=subst_parameters e Y0)(a:=ss e a0)(D:=subst_term e D0)
 (base:=clocked R0 Pol)(A:=mon base X0 Z0 P0 w0 K0 Y0 a0 D0(w0 3)(w0 4)(w0 5))
 (acct:funds G X Z P w I U D V C oh th K Y(a 1)F T R b v ctrl)(money:derives G(funded v K))(prior0:ArithmeticDevelopedLowerSortReturn.witness G(dst F T R)(w 7))
 (view:site G A p q d(app kind)s(r 9))(es:derives G(edges q kind s r))(rec:derives G(call A p d kind s r))
 (fr:frame G p kind s d r F0)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy mark flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (done:derives G(ArithmeticUniformSweepWitness.transition base p(s 1)(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (respond:firing (Eq(s 1)(w 3)::G) X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol->
 derives (Eq(s 1)(w 3)::G)(resp X Z P w K Y(address(s 1)a)D p(s 1)(w 4)(w 5)(phys s)(tag s)(r 9)mark)):
 derives G(ArithmeticUniformSweepWitness.transition A p(s 1)(phys s)(tag s)(s 10)Zero(r 9)mark flag).
Proof.
 apply and_intro;[apply ArithmeticDevelopedPhysicalQueryMotive.enter;exact(and_left _ _ _ done)|].
 eapply ArithmeticDevelopedPhysicalQueryMotive.install_edge;[exact(and_right _ _ _ done)|].
 pose(site0:=ArithmeticDevelopedPhysicalQueryMotive.base_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ view).
 pose(kids:=ArithmeticDevelopedPhysicalQueryMotive.base_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rec).
 pose(lhs:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ rec))).
 pose(rhs:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rec))).
 pose(ask:=ArithmeticDevelopedPhysicalQueryMotive.read_edge G base X0 Z0 P0 w0 K0 Y0 a0 D0(w0 3)(w0 4)(w0 5)).
 pose(leftq:=ask p(s 1)(s 2)(s 4)(s 6)_ (lam(r 2)(r 3))(r 4)(r 5)lhs).
 pose(rightq:=ask p(s 1)(s 3)(s 5)(s 7)_ (r 6)(r 7)(r 8)rhs).
 apply imp_intro;match goal with |-derives (?H::?L) _=>pose(J:=H::L);pose(up:=fun A(c:derives G A)=>under L H _ c);pose(lvl:=here L H)end.
 assert(event:firing J X Z P w K Y a D I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol).
 { constructor.
   - destruct acct as [grant ok root decl res paid place my];constructor;try solve[apply up;assumption].
     eapply ArithmeticFusedOperandBranches.under_resources;exact res.
   - exact lvl.
   - exact(up _ money).
   - destruct prior0 as [sort|N inc prior1];[apply ArithmeticDevelopedLowerSortReturn.BySort;exact(up _ sort)|eapply ArithmeticDevelopedLowerSortReturn.ByReturn;[exact(up _ inc)|exact(up _ prior1)]].
   - destruct site0 as [supply enabled [fn arg] rules cap parent before scope actual];constructor;try solve[apply up;assumption].
     split;apply up;assumption.
   - exact(up _ es).
   - exact(up _ kids).
   - destruct fr;constructor;apply up;assumption.
   - exact(up _ align).
   - exact(up _ cp).
   - exact(up _ post).
   - exact(imp_elim _ _ _ (up _ leftq)lvl).
   - exact(imp_elim _ _ _ (up _ rightq)lvl). }
 exact(respond event).
Qed.
Theorem copy G X0 Z0 P0 w0 K0 Y0 a0 D0 I U V C oh th F T R b v ctrl
 p q d kind s r F0 Copy mark flag R0 Pol
 (e:=env p)(X:=sx e X0)(Z:=subst_term e Z0)(P:=sp e P0)(w:=ss e w0)(K:=subst_parameters e K0)(Y:=subst_parameters e Y0)(a:=ss e a0)(D:=subst_term e D0)
 (base:=clocked R0 Pol)(A:=mon base X0 Z0 P0 w0 K0 Y0 a0 D0(w0 3)(w0 4)(w0 5))
 (acct:funds G X Z P w I U D V C oh th K Y(a 1)F T R b v ctrl)(money:derives G(funded v K))(prior0:ArithmeticDevelopedLowerSortReturn.witness G(dst F T R)(w 7))
 (view:site G A p q d(app kind)s(r 9))(es:derives G(edges q kind s r))(rec:derives G(call A p d kind s r))
 (fr:frame G p kind s d r F0)(align:derives G(aligned s r))(cp:derives G(cert(worker p s r d)Copy mark flag))(post:derives G(ArithmeticUniformSweepBeta.post p s r d mark flag))
 (done:derives G(ArithmeticUniformSweepWitness.transition base p(s 1)(phys s)(tag s)(s 10)Zero(r 9)mark flag))
 (higher:remaining G X Z P w K Y a D p s r mark):
 derives G(ArithmeticUniformSweepWitness.transition A p(s 1)(phys s)(tag s)(s 10)Zero(r 9)mark flag).
Proof.
 apply(copy_using G X0 Z0 P0 w0 K0 Y0 a0 D0 I U V C oh th F T R b v ctrl p q d kind s r F0 Copy mark flag R0 Pol acct money prior0 view es rec fr align cp post done).
 intro event;apply(answers event);intros L f t l u m W g h move.
 exact(higher L f t l u m W g h(fun B h=>move _ (under G(Eq(s 1)(w 3)) B h))).
Qed.
End ArithmeticDevelopedPhysicalCopyRules.
Print Assumptions ArithmeticDevelopedPhysicalCopyRules.copy.
Print Assumptions ArithmeticDevelopedPhysicalCopyRules.copy_using.
