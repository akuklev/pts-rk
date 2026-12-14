(** At the original selected firing, construct both actual classifier readings
    of the caller's normal product and retain the price of the developed script. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticFactTransport ArithmeticFusedSymbolicReadProduct
 ArithmeticFusedSymbolicReadPath ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicDevelopedHead ArithmeticFusedSymbolicFiringProduct
 ArithmeticFusedSymbolicClassifierHead ArithmeticFusedSymbolicClassifierAdvance ArithmeticGuardedHeadStorePath ArithmeticStandardChainSyntax ArithmeticStandardProgram
 ArithmeticSuperdevelopment ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentBinder
 ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticFusedHigherComponentScripts ArithmeticFusedHigherProductInterface ArithmeticSourceBetaLeafCases
 ArithmeticNormalizedApplicationOrigin ArithmeticNeutralLiteralEndpoint ArithmeticCapturedDependentApplication ArithmeticTypedSourceTransfer ArithmeticParallelPassObservation
 ArithmeticProductResidualHistories ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction
 ArithmeticOriginalApplicationOccurrences ArithmeticLiftedPassConstructors ArithmeticRetainedRouteSyntax ArithmeticFusedSymbolicSelectedFire ArithmeticGreedyBetaInterfaces
 ArithmeticSourceStageSelection ArithmeticSourcePremiseInduction ArithmeticDomainSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedClassifierCaller ArithmeticFusedHigherFiringInterface ArithmeticTypedSourcePackets.
Module ArithmeticDevelopedClassifierFiring.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSourceLocations.ArithmeticSourceLocations EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation product:=ArithmeticFusedSymbolicReadProduct.product. Local Abbreviation exposed:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation includes:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation origins:=ArithmeticSelectedStampWitness.obs. Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation fire:=ArithmeticFusedSymbolicSelectedFire.joined. Local Abbreviation smaller:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts. Local Abbreviation branches:=ArithmeticProductResidualHistories.branches.
Local Abbreviation interface:=ArithmeticGreedyBetaInterfaces.interface.
Local Ltac fields:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Theorem at_firing G e ma mb mc mr md ind height w p wa wc wt wx limit oq oi oh ou oz
 X K liftp A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab
 Q qp W R prod countlift ar br aa bb L H arg ca av cb bv h j d F Vn Z
 (O:obs G e ma mb mc mr md ind height w p wa wc wt wx limit oq oi oh ou oz)
 (mp:derives G (conditions(origins X)))(mk:derives G (ArithmeticOccurrenceCopyDescent.models K))(idx:derives G (ArithmeticOccurrenceVariableAction.num K c Zero))
 (src:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ(p 2))(xt(p 3)(pi A B))(var c)x(pi U V)s))
 (hu:derives G (ty (origins X)(p 2)(p 3)(lam A body)(pi A B)))
 (T:derives G (ArithmeticLiftedPassConstructors.tables(pass liftp)))(M:derives G (mod ((pass liftp)3)((pass liftp)2)))
 (hit:derives G (fire liftp K Zero (lam A body) weight x xl outer t tag z (p 2) body r k m u a x0 b0 y b v lab))
 (pin0:derives G (Eq (wx 7)(lam A body)))(mat:derives G (mod W R))
 (physical:derives G (branches W R qp (p 2) Zero (wx 7) U V prod (p 12) countlift ar br aa bb L H))
 (mq:derives G (conditions Q))(fr:derives G (ArithmeticParallelPassObservation.frame qp))(inc:derives G (includes (at_model w) Q))
 (parent:derives G (parts (at_model w)(Succ(p 2))(xt(p 3)(wa 7))(app(var c)x)arg(wc 7)U V ca av cb bv h j d))
 (kids:derives G (smaller Q (p 2)(p 3)F Vn aa bb oz ca cb))
 (go:forall J g old new P before after,mv G J g->derives J(conditions P)->derives J(Le after before)->
    derives J(ArithmeticTypedSourcePackets.read P (rn g(p 2))old before(pi(rn g aa)(rn g bb)))->
    derives J(ArithmeticTypedSourcePackets.read P (rn g(p 2))new after(pi(rn g aa)(rn g bb)))->
    ArithmeticFusedSymbolicClassifierAdvance.advanced J (rn g(p 2))(rn g B)(rn g v)old new->
    derives J(rename_formula g Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedHigherFiringInterface.at_firing _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
 X K liftp A B c x U V s body weight xl outer t tag z r k m u a x0 b0 y b v lab Q qp W R prod countlift ar br aa bb L H arg ca av cb bv h j d F Vn Z
 O mp mk idx src hu T M hit pin0 mat physical mq fr inc parent kids).
 intros J g old new terminal dom cod sh root script m1 ad path site caller.
 eapply (ArithmeticDevelopedClassifierCaller.at_product _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ad path caller).
 intros D f P bef aft m2 models fee rd0 rd1;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m2 ad);repeat rewrite rename_term_comp in ad1.
 rewrite ArithmeticBinaryConstructors.binary_rename in rd0,rd1;repeat rewrite rename_term_comp in rd0,rd1.
 exact(go D (fun i=>f(g i)) _ _ P bef aft (ArithmeticSourceStageSelection.compose _ _ _ _ _ m1 m2)models fee rd0 rd1 ad1).
Qed.
End ArithmeticDevelopedClassifierFiring.
Print Assumptions ArithmeticDevelopedClassifierFiring.at_firing.

(** A selected root inherits the operand's whole result tree. The remaining
    edge asks about a lambda result at the original application. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticTreeCodes
 ArithmeticRankedRedexProgram ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticUniformSweepBeta ArithmeticUniformSweepWitness
 ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedOperandLookup ArithmeticFusedOccurrenceCopyChoice
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyActiveDeadline ArithmeticFusedOccurrenceCopyDeadline
 ArithmeticFusedOccurrenceCopyRigid ArithmeticFusedOccurrenceCopyTreeBuild ArithmeticFusedOccurrenceCopySweep
 ArithmeticDevelopedFilteredDeadline ArithmeticDevelopedRegisteredPrices ArithmeticLiftedPassInvariant
 ArithmeticDevelopedNormalReturn ArithmeticFusedOccurrenceCopySpineReturn ArithmeticDevelopedReturnCases
 ArithmeticDevelopedReturnPrices ArithmeticDevelopedRigidReturn ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticSourceModelWitnesses ArithmeticUniformStampObservers
 ArithmeticUniformRankedNodes ArithmeticSuperdevelopmentSubstitutionInduction.
Module ClassifierCopyBranches.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation seed := ArithmeticFusedSelectedOperandLookup.motive.
Definition grant := ArithmeticDevelopedFilteredDeadline.grant seed.
Local Abbreviation fixed := ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation Q := (fixed grant).
Local Abbreviation lex := ArithmeticFusedSelectedOrigins.motive.
Local Abbreviation core := (ArithmeticFusedOccurrenceCopyMotive.linked (ArithmeticFusedOccurrenceCopyDeep.nested lex Q) Q).
Local Abbreviation app := ArithmeticUniformSweepBetaSource.app.
Local Abbreviation label := ArithmeticUniformSweepBetaSource.label.
Local Abbreviation shape := ArithmeticFusedOccurrenceCopyHead.shape.

Section Copy.
Context {G P p q d old s r L C a h}
 (S : ArithmeticUniformSweepSite.site G (ArithmeticFusedOccurrenceCopyPolicy.observed Q P)
        p q d (ArithmeticRankedRedexProgram.Application old) s (r 9))
 (E : derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
 (V : derives G (ArithmeticUniformSweepProvenance.call (ArithmeticFusedOccurrenceCopyPolicy.observed Q P)
        p d old s r))
 (F : ArithmeticUniformSweepBetaSource.frame G p old s d r L)
 (cp : derives G (ArithmeticUniformContractumSupply.certified (ArithmeticUniformSweepBetaSource.worker p s r d) C a h))
 (N : derives G (ArithmeticUniformSweepBeta.post p s r d a h)).
Local Notation hit := (ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedOccurrenceCopyBetaEdge.tables p s r d C) Zero (r 3)).
Local Notation result := (ArithmeticUniformSweepWitness.transition core p (s 1) (app s) (label s) (s 10) Zero (r 9) a h).
Local Notation base_site := (ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ S).
Local Notation children := (ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ V).

Lemma selected_tree (picked : derives G hit) :
 derives G (ArithmeticFusedOccurrenceCopyTreeLive.good Q p (s 1) (r 9) a).
Proof.
 pose (copy:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 exact (ArithmeticFusedOccurrenceCopyBetaEdge.selected_subtree G (ArithmeticFusedOccurrenceCopyPolicy.gate P)
   Q p _ d old s r a V (and_left _ _ _ copy) (and_right _ _ _ copy) picked).
Qed.

Theorem selected_nonlambda (picked : derives G hit) (flat : derives G (Not (shape true (r 9)))) :
 derives G result.
Proof.
 eapply (ArithmeticFusedOccurrenceCopyActiveDeadline.from_tree G Q p q d old s r L C a h base_site children F cp N).
 - exact (selected_tree picked).
 - eapply ArithmeticDevelopedReturnPrices.returns;[exact (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|
     exact (and_left _ _ _ N)|apply ArithmeticDevelopedReturnCases.nonlambda;exact flat].
Qed.

(** Selection is unnecessary for an actual variable or sort result. *)
Theorem rigid_leaf v c (leaf : derives G (Eq (r 9) (unary (ArithmeticFusedOccurrenceCopyTreeBuild.leaf_tag v) c))) :
 derives G result.
Proof.
 apply (ArithmeticFusedOccurrenceCopyDeadline.at_copy G Q p q d old s r L C a h base_site children F cp N).
 exact (ArithmeticFusedOccurrenceCopyRigid.at_leaf G Q p d old s r L C a h v c F cp leaf).
Qed.

(** The registered application edge discharges the extra normal and spine
    queries; the reader need only answer the original operand query. *)
Theorem selected_with_answer (picked : derives G hit)
 (returned : derives G (ArithmeticFusedOccurrenceCopyMotive.answers (fixed seed) p (s 1)
                (app s) (label s) (r 9) a)) : derives G result.
Proof.
 pose (row:=ArithmeticUniformSweepSite.parent base_site).
 pose (tables:=ArithmeticLiftedPassInvariant.graphs _ (ArithmeticFusedOccurrenceCopySweep.enrich core)
   _ _ (ArithmeticUniformSweepSite.enabled base_site)).
 pose (edge:=ArithmeticDevelopedRegisteredPrices.registered G grant p q d old s r L C a h base_site E children F cp N).
 pose (old_shape:=ArithmeticDevelopedRigidReturn.not_lambda G TApp (ArithmeticTreeCodes.pair_term (s 2) (s 3))
   (app s) ltac:(discriminate) (eq_reflexivity _ _)).
 eapply (ArithmeticFusedOccurrenceCopyActiveDeadline.from_tree G Q p q d old s r L C a h base_site children F cp N).
 - exact (selected_tree picked).
 - eapply ArithmeticFusedOccurrenceCopySpineReturn.response;[exact tables|exact edge|exact (and_left _ _ _ row)|].
   eapply ArithmeticDevelopedNormalReturn.answers;[exact (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|
     exact tables|exact edge|exact row|exact old_shape|exact returned].
Qed.

(** The right child's response is already in the clocked call. At a changed
    lambda, route the original application query to that child's actual
    pre-sweep term and stamp, with the same two prices. *)
Theorem selected_at_operand (picked : derives G hit)
 (route : forall J f i j, ArithmeticSourceModelWitnesses.extends G J f ->
   let p' := ArithmeticSuperdevelopmentSubstitutionInduction.ren f p in
   derives J (Le i (ArithmeticUniformStampObservers.rank_size p')) ->
   derives J (Le j (ArithmeticUniformStampObservers.rank_size p')) ->
   derives J (shape true (rename_term f (r 9))) ->
   derives J (ArithmeticFusedOccurrenceCopyRequests.key (fixed seed) true p' (rename_term f (s 1))
                (rename_term f (app s)) (rename_term f (label s)) i j) ->
   derives J (ArithmeticFusedOccurrenceCopyRequests.key Q true p' (rename_term f (s 1))
                (rename_term f (s 3)) (rename_term f (s 5)) i j)) : derives G result.
Proof.
 pose (receipt:=ArithmeticFusedOccurrenceCopyBetaEdge.inner _ _ _ _ _ _ _ _ _ _ F cp).
 pose (same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _
   (and_left _ _ _ receipt) (and_right _ _ _ receipt) picked).
 pose (rhs:=ArithmeticFusedOccurrenceCopyDeep.at_argument G (ArithmeticFusedOccurrenceCopyPolicy.gate P) Q p d old s r V).
 apply (selected_with_answer picked).
 apply ArithmeticFusedOccurrenceCopyRequests.introduce;intros J f i j more bi bj issued;apply imp_intro.
 pose (lam0:=shape true (rename_term f (r 9))).
 pose (m:=fun X (H:derives G X)=>under J lam0 _ (more _ H)).
 pose (key0:=route _ f i j m (under _ _ _ bi) (under _ _ _ bj) (here _ _) (under _ _ _ issued)).
 pose proof (m _ rhs) as response;unfold ArithmeticFusedOccurrenceCopyMotive.answers in response;
   rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren in response.
 pose (ask:=ArithmeticFusedOccurrenceCopyRequests.use _ _ _ _ _ _ _ _ _ i j response (under _ _ _ bi) (under _ _ _ bj) key0).
 pose (et:=m _ (and_left _ _ _ same));pose (el:=m _ (and_right _ _ _ same)).
 eapply ArithmeticFusedOccurrenceCopyInterfaceUse.point;[exact et|exact el|].
 eapply imp_elim;[exact ask|]. eapply ArithmeticFusedOccurrenceCopyRigid.change;[exact et|apply here].
Qed.

(** At a literal returned lambda, its annotation and body prices are
    compared with the two numbers of the original operand query. *)
Theorem selected_with_prices (picked : derives G hit)
 (prices : ArithmeticDevelopedReturnPrices.compares G (fixed seed) p d (s 1) (app s) (label s) (r 9) a (s 10)) :
 derives G result.
Proof.
 apply (selected_with_answer picked).
 eapply ArithmeticDevelopedReturnPrices.returns;[exact (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)|
   exact (and_left _ _ _ N)|exact prices].
Qed.
End Copy.
End ClassifierCopyBranches.
Print Assumptions ClassifierCopyBranches.selected_tree.
Print Assumptions ClassifierCopyBranches.selected_nonlambda.
Print Assumptions ClassifierCopyBranches.rigid_leaf.
Print Assumptions ClassifierCopyBranches.selected_with_answer.
Print Assumptions ClassifierCopyBranches.selected_at_operand.
Print Assumptions ClassifierCopyBranches.selected_with_prices.
