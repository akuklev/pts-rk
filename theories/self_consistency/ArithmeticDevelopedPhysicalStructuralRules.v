(** The registered queries on the structural sweep rules. A lambda keeps
    its physical constructor, so its source has an original leaf receipt. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticTreeCodes ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticTreeDeductions ArithmeticCallSyntax ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedOperandScene ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandBranches ArithmeticFusedSymbolicOffsetRoot
 ArithmeticTypingRowDescent ArithmeticTypedSourceTransfer ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticDevelopedSourcePolicy ArithmeticDevelopedDeclarationLink
 ArithmeticFusedOccurrenceCopyHead ArithmeticDevelopedRigidReturn ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedRegisteredBeta ArithmeticDevelopedFrameBetaQueries
 ArithmeticDevelopedPhysicalSourceQueries ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalQueryLeaves
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticUniformSweepNodeFrame
 ArithmeticUniformSweepStructural ArithmeticUniformStampObservers ArithmeticLiftedPassInvariant ArithmeticLiftedPassStorage
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyMotive
 ArithmeticFusedSelectedQueryPolicy ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedPhysicalStructuralRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term). Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation rm:=rename_parameters. Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub.
Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters. Local Abbreviation env:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation request:=ArithmeticDevelopedPhysicalQueryMotive.request. Local Abbreviation mon:=ArithmeticDevelopedPhysicalQueryMotive.monitor.
Local Abbreviation address:=ArithmeticDevelopedPhysicalQueryMotive.address. Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge. Local Abbreviation step:=ArithmeticUniformSweepWitness.transition.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier. Local Abbreviation scene:=ArithmeticFusedOperandScene.scene.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation core:=ArithmeticFusedOccurrenceCopyPolicy.base.
Local Abbreviation grid:=ArithmeticLiftedPassStorage.fields. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation src:=ArithmeticRankedRedexCases.source. Local Abbreviation lab:=ArithmeticRankedRedexCases.stamp. Local Abbreviation grade:=ArithmeticRankedRedexCases.grade. Local Abbreviation flag:=ArithmeticRankedRedexCases.flag.
Local Abbreviation kind:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation dest:=ArithmeticUniformSweepNodeFrame.dest. Local Abbreviation out:=ArithmeticUniformSweepNodeFrame.out.
Local Abbreviation Leaf:=ArithmeticRankedRedexProgram.Leaf. Local Abbreviation Binder:=ArithmeticRankedRedexProgram.Binder.
Record budget G X Z P w I U D V C oh th K Y E F T R b v ctrl:=Budget {
 granted:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V C oh th);
 ready:derives G(ArithmeticSelectedStampLeaves.ready X); root:derives G(Eq(w 0)(Succ(w 3)));
 declaration:derives G(ArithmeticDevelopedDeclarationLink.declared(obs X)(w 3)(w 4)(w 1)V);
 resources:sup G(obs X)K(dst F T R)F T R b v ctrl; paid:derives G(stamp(obs X)K(dst F T R)F v ctrl(ord(obs X)));
 place:derives G(scene(obs X)F v ctrl(w 3)(w 4)E D(w 5)); observer:derives G(ArithmeticTypedSourceTransfer.models Y) }.
Lemma depth_inst Q F v r n k E D u:
 inst n(scene(rm S Q)(rf S F)(shift_term v)(rr S r)(Var 0)(shift_term k)(shift_term E)(shift_term D)(shift_term u))=scene Q F v r n k E D u.
Proof. unfold inst;rewrite ArithmeticFusedOperandScene.scene_sub,parameters_inst,ArithmeticTypingOffsetParameters.parameters_inst,!instantiate_shift_term;
 apply ArithmeticDevelopedFrameBetaQueries.scene_ext;intro i;apply instantiate_shift_term. Qed.
Lemma depth_at G Q F v r n m k E D u (eq:derives G(Eq n m))(h:derives G(scene Q F v r n k E D u)):derives G(scene Q F v r m k E D u).
Proof. pose(cast:=eq_subst G n m(scene(rm S Q)(rf S F)(shift_term v)(rr S r)(Var 0)(shift_term k)(shift_term E)(shift_term D)(shift_term u))eq).
 rewrite !depth_inst in cast;exact(cast h). Qed.
Lemma not_app G x y:derives G(Not(shape false(binary TLam x y))).
Proof.
 apply imp_intro;eapply(ArithmeticDevelopedRegisteredLeaf.split_head _ false _ _ (here G _));intros J f a b move eq0.
 rewrite ArithmeticBinaryConstructors.binary_rename in eq0;eapply ArithmeticTreeDeductions.unary_distinct;[|exact eq0];discriminate.
Qed.
Lemma absent G X Z P w K Y a D n k arg p m t l y b (neg:derives G(Not(shape true y))):
 derives G(request X Z P w K Y a D n k arg p m t l y b).
Proof. apply imp_intro,ArithmeticDevelopedPhysicalSourceQueries.absent,under;exact neg. Qed.
Theorem leaf G A X Z P w K Y a D n k arg p (s:fs) leaf0
 (base:derives G(edge A p(s 1)(src(Leaf leaf0)s)(lab(Leaf leaf0)s)(grade(Leaf leaf0)s)Zero(src(Leaf leaf0)s)(lab(Leaf leaf0)s)Zero)):
 derives G(edge(mon A X Z P w K Y a D n k arg)p(s 1)(src(Leaf leaf0)s)(lab(Leaf leaf0)s)(grade(Leaf leaf0)s)Zero(src(Leaf leaf0)s)(lab(Leaf leaf0)s)Zero).
Proof. eapply ArithmeticDevelopedPhysicalQueryMotive.install_edge;[exact base|apply absent].
 destruct leaf0;[eapply(ArithmeticDevelopedRigidReturn.not_lambda G TVar(s 2))|eapply(ArithmeticDevelopedRigidReturn.not_lambda G TSort(s 2))];[discriminate|apply eq_reflexivity|discriminate|apply eq_reflexivity].
Qed.
Theorem retain G X0 Z0 P0 w0 K0 Y0 a0 D0 I U V C oh th F T R b v ctrl R0 Pol p q d bit ty s result x y l a h j
 (e:=env p)(X:=sx e X0)(Z:=subst_term e Z0)(P:=sp e P0)(w:=ss e w0)(K:=subst_parameters e K0)(Y:=subst_parameters e Y0)(addr:=ss e a0)(D:=subst_term e D0)
 (base:=clocked R0 Pol)(A:=mon base X0 Z0 P0 w0 K0 Y0 a0 D0(w0 3)(w0 4)(w0 5))(k:=kind bit ty)(s1:=out bit s d x y l a h j)(r:=dest bit ty)
 (fund:budget G X Z P w I U D V C oh th K Y(addr 1)F T R b v ctrl)(view:site G A p q d k s result)
 (done:derives G(step base p(s 1)(src k s)(lab k s)(grade k s)(flag k)(src r s1)(lab r s1)(flag r))):
 derives G(step A p(s 1)(src k s)(lab k s)(grade k s)(flag k)(src r s1)(lab r s1)(flag r)).
Proof.
 apply and_intro;[apply ArithmeticDevelopedPhysicalQueryMotive.enter;exact(and_left _ _ _ done)|].
 eapply ArithmeticDevelopedPhysicalQueryMotive.install_edge;[exact(and_right _ _ _ done)|].
 destruct bit,ty;try solve[apply absent;first[eapply(ArithmeticDevelopedRigidReturn.not_lambda G TPi(ArithmeticTreeCodes.pair_term x y));[discriminate|apply eq_reflexivity]|eapply(ArithmeticDevelopedRigidReturn.not_lambda G TApp(ArithmeticTreeCodes.pair_term x y));[discriminate|apply eq_reflexivity]]].
 pose(site0:=ArithmeticDevelopedPhysicalQueryMotive.base_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ view).
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(ArithmeticFusedOccurrenceCopySweep.enrich(core R0 Pol))p q(ArithmeticUniformSweepSite.enabled site0)).
 pose(real:=ArithmeticLiftedPassInvariant.trace_out G(ArithmeticFusedOccurrenceCopySweep.enrich(core R0 Pol))p(s 1)(src k s)(lab k s)(grade k s)(flag k)(src r s1)(lab r s1)(flag r)(and_right _ _ _ done)).
 pose(supplied:=ArithmeticUniformSweepSite.supplied0 site0).
 pose(raw:=ArithmeticDevelopedRegisteredBeta.raw_table G p q store(and_left _ _ _ (and_right _ _ _ supplied))).
 destruct fund as [auth ok depth decl res price here0 observer0].
 apply imp_intro;match goal with |-derives (?H::?L) _=>pose(J:=H::L);pose(up:=fun A(c:derives G A)=>under L H _ c);pose(lvl:=here L H);
 pose(support:=ArithmeticFusedOperandBranches.under_resources G H _ _ _ _ _ _ _ _ _ res)end.
 eapply(ArithmeticDevelopedPhysicalQueryLeaves.at_source J X Z P w I U D V C oh th(address(s 1)addr)p(s 1)(src k s)(lab k s)(grid p)(src r s1)(lab r s1)
 K F T R b v ctrl(w 4)D(w 5)Y(up _ auth)lvl).
 - apply not_app.
 - apply up;exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 - exact(up _ real).
 - exact(up _ raw).
 - exact(up _ (and_left _ _ _ supplied)).
 - exact(up _ ok).
 - exact(up _ depth).
 - exact(up _ decl).
 - exact support.
 - exact(up _ price).
 - eapply depth_at;[apply symmetry;exact lvl|exact(up _ here0)].
 - exact(up _ observer0).
Qed.
End ArithmeticDevelopedPhysicalStructuralRules.
Print Assumptions ArithmeticDevelopedPhysicalStructuralRules.retain.
