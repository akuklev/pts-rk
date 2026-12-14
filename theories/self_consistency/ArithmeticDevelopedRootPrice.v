(** At a zero-cutoff function hit the old domain is a weakening of the
    replacement domain.  Its two formation prices can be read in the small
    checker without a recursive substitution-typing row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax
 ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticProductFormationRead ArithmeticNormalReadIdentity ArithmeticFusedZeroHead ArithmeticFusedSelectedResultWeakening
 ArithmeticDevelopedCertifiedShift ArithmeticDevelopedEnclosingCutoffRead ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticDomainSyntax
 ArithmeticCapturedBetaEndpoint ArithmeticArgumentPruning ArithmeticGreedyClassifierGrades ArithmeticRankStampVariableGrade
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTypedModelSyntax ArithmeticDevelopedReadbackAgreement
 ArithmeticFusedPathDeclarationProductSource ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSourceBinderOffsets
 ArithmeticDevelopedFiringDecrease ArithmeticDevelopedRegisteredInputTyping ArithmeticDevelopedDeclarationPolicy
 ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassProgram ArithmeticLiftedPassCases ArithmeticFusedOccurrenceCopyChoice
 ArithmeticDevelopedSelectedPathContext ArithmeticDevelopedClassifierOriginRight ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedPhysicalQueryMotive ArithmeticDevelopedPhysicalCopyRules
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticUniformStampObservers ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedQueryTable
 ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyRequests ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticUniformRankedNodes
 ArithmeticDevelopedFilteredDeadline ArithmeticFusedSelectedOperandLookup.
Module ArithmeticDevelopedRootPrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation prices:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation wk:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].
Local Lemma amounts G P n D A B c a d b i j (same:derives G(And(Eq i a)(Eq j b))) (h:derives G(prices P n D A B c a d b)):
 derives G(prices P n D A B c i d j).
Proof.
 pose(left0:=and_left _ _ _ same);pose(right0:=and_right _ _ _ same).
 apply and_intro;apply and_intro;[exact(and_left _ _ _ (and_left _ _ _ h))| |exact(and_left _ _ _ (and_right _ _ _ h))|].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ h))];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ h))];eqs.
Qed.

Local Lemma compare G Q Y n D U g q L H A B c i d j ca a cb b
 (mq:derives G(conditions Q)) (my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (binder:derives G(sorted Q n D U g q)) (normal:derives G(nf Q n U)) (before:derives G(prices Y n D L H c i d j))
 (after:derives G(prices Q (Succ n)(xt D U) A B ca a cb b)) (image:wit G Shift[Zero;pi L H;pi A B]):
 derives G(And(Eq i a)(Eq j b)).
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (Add(ArithmeticGreedyClassifierGrades.footprint Q)(ArithmeticGreedyClassifierGrades.footprint Y))).
 intros J f R N T table more _ _ _ _ big;cbn[rename_formula].
 pose (mq1:=ltac:(lift more mq conditions_rename):derives J(conditions(rm f Q))).
 pose (my1:=ltac:(lift more my ArithmeticTypedSourceTransfer.models_rename):derives J(ArithmeticTypedSourceTransfer.models(rm f Y))).
 pose (iq:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ mq1) big
   (ArithmeticAdditionCancellation.extend_right J _ _)).
 pose (iy:=ArithmeticRankStampVariableGrade.include_models _ _ _ _ _ _ _ my1 big (ArithmeticDigitBounds.extend_left J _ _)).
 pose proof (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ more image) as shifted.
 cbn [map rename_term] in shifted;rewrite !ArithmeticBinaryConstructors.binary_rename in shifted.
 pose proof (more _ after) as dest;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in dest.
 eapply (ArithmeticFusedSelectedResultWeakening.compare J _ (rm f Q) (rn f n)(rn f D)(rn f U)(rn f g)(rn f q)
   (rn f L)(rn f H)(rn f A)(rn f B)(rn f c)(rn f i)(rn f d)(rn f j)(rn f ca)(rn f a)(rn f cb)(rn f b)
   big (ArithmeticTypedSourceTransfer.joint _ _ mq1));[| | |exact dest|exact shifted].
 - eapply ArithmeticGreedyClassifierGrades.lift_sort;[exact iq|lift more binder ArithmeticWorkerBodyLabelledLambda.sorted_rename].
 - eapply (ArithmeticTypedSourceTransfer.auxiliary J (rm f Q) _ ArithmeticNormalizedProgram.Normal [rn f n;rn f U] iq);lift more normal ArithmeticHereditaryNormalSyntax.normal_rename.
 - eapply ArithmeticRankedLookupInterfaces.copy;[exact iy|lift more before ArithmeticRankedLookupInterfaces.grades_ren].
Qed.

Theorem at_product G Q M Y n D U g q L H A B c i d j S goal
 (mq:derives G(conditions Q)) (mm:derives G(conditions M)) (into:derives G(ArithmeticTypedSourceTransfer.includes Q M))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y)) (binder:derives G(sorted Q n D U g q)) (normal:derives G(nf Q n U)) (before:derives G(prices Y n D L H c i d j))
 (type0:derives G(ty Q (Succ n)(xt D U)(pi A B)S)) (formed:derives G(nf M (Succ n)(pi A B)))
 (image:wit G Shift[Zero;pi L H;pi A B])
 (use:forall J f ca cb,mv G J f -> derives J(prices (rm f Q)(Succ(rn f n))(xt(rn f D)(rn f U))(rn f A)(rn f B)ca(rn f i)cb(rn f j)) ->
  derives J(rename_formula f goal)):derives G goal.
Proof.
 pose (domain:=ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.PiNode (Succ n) A B mm formed).
 eapply (ArithmeticProductFormationRead.members_using G Q (Succ n)(xt D U) A B S goal (ArithmeticTypedSourceTransfer.joint _ _ mq) type0).
 - intros J f h u more read0. eapply (ArithmeticNormalReadIdentity.readback_identity _ true _ _ _ _ _ _ h u
     (normal_model _ _ ltac:(lift more mm conditions_rename)) ltac:(lift more domain ArithmeticHereditaryNormalSyntax.normal_rename)).
   eapply ArithmeticTypedSourceTransfer.auxiliary;[lift more into ArithmeticTypedSourceTransfer.includes_rename|exact read0].
 - intros J f ca a cb b more old;rewrite ArithmeticBinaryConstructors.binary_rename in old.
   pose proof (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ more image) as shifted.
   cbn [map rename_term] in shifted;rewrite !ArithmeticBinaryConstructors.binary_rename in shifted.
   pose (ok:=ltac:(lift more mq conditions_rename):derives J(conditions(rm f Q))).
   pose(same:=compare J (rm f Q)(rm f Y)(rn f n)(rn f D)(rn f U)(rn f g)(rn f q)(rn f L)(rn f H)(rn f A)(rn f B)
     (rn f c)(rn f i)(rn f d)(rn f j)ca a cb b ok ltac:(lift more my ArithmeticTypedSourceTransfer.models_rename)
     ltac:(lift more binder ArithmeticWorkerBodyLabelledLambda.sorted_rename) ltac:(lift more normal ArithmeticHereditaryNormalSyntax.normal_rename)
     ltac:(lift more before ArithmeticRankedLookupInterfaces.grades_ren) old shifted).
   exact (use J f ca cb more (amounts _ _ _ _ _ _ _ _ _ _ _ _ same old)).
Qed.
(** Project the genuine product shift from the signed callee. *)
Lemma domain_shift G L H cod W C (link:derives G(wk Zero (pi(pi L H)cod)(pi W C))):
 derives G(wk Zero (pi L H) W).
Proof.
 eapply ArithmeticDevelopedCertifiedShift.open_witness;[exact link|].
 intros J f R more data;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in *.
 pose (md:=and_left _ _ _ data). pose (sh:=and_right _ _ _ data).
 eapply ArithmeticDevelopedCertifiedShift.record;[exact md|].
 exact(and_left _ _ _ (ArithmeticFusedSelectedResultWeakening.pieces J _ R _ _ _ _ md sh)).
Qed.

Theorem at_domain G Q M Y n D U g q L H cod W C c i d j S goal
 (mq:derives G(conditions Q)) (mm:derives G(conditions M)) (into:derives G(ArithmeticTypedSourceTransfer.includes Q M))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y)) (binder:derives G(sorted Q n D U g q)) (normal:derives G(nf Q n U)) (before:derives G(prices Y n D L H c i d j))
 (type0:derives G(ty Q (Succ n)(xt D U)W S)) (formed:derives G(nf M (Succ n)W))
 (link:derives G(wk Zero(pi(pi L H)cod)(pi W C)))
 (use:forall J f A B ca cb,mv G J f -> derives J(Eq(rn f W)(pi A B)) ->
   derives J(prices (rm f Q)(Succ(rn f n))(xt(rn f D)(rn f U)) A B ca(rn f i)cb(rn f j)) ->
   derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(shifted:=domain_shift G L H cod W C link).
 pose(product:=ArithmeticDevelopedEnclosingCutoffRead.original_product G Zero L H cod W C link).
 eapply (ArithmeticFusedPathDeclarationRecoveredProduct.open0 G W goal product);intros J f A B more eq.
 pose proof (more _ shifted) as sh;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,ArithmeticBinaryConstructors.binary_rename in sh.
 eapply (ArithmeticDevelopedCertifiedShift.open_witness J Zero (pi(rn f L)(rn f H))(rn f W) _ sh).
 intros K h R later receipt.
 pose(fh:=fun k=>h(f k)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later).
 rewrite ArithmeticDomainSyntax.rename_formula_comp. pose proof(later _ eq)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in e.
 pose(md:=and_left _ _ _ receipt). pose(action:=and_right _ _ _ receipt).
 rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in md,action.
 pose proof (both _ type0) as tt0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tt0.
 pose proof (both _ formed) as nn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn.
 eapply (at_product K (rm fh Q)(rm fh M)(rm fh Y)(rn fh n)(rn fh D)(rn fh U)(rn fh g)(rn fh q)(rn fh L)(rn fh H)(rn h A)(rn h B)
   (rn fh c)(rn fh i)(rn fh d)(rn fh j)(rn fh S) _ ltac:(lift both mq conditions_rename) ltac:(lift both mm conditions_rename)
   ltac:(lift both into ArithmeticTypedSourceTransfer.includes_rename) ltac:(lift both my ArithmeticTypedSourceTransfer.models_rename)
   ltac:(lift both binder ArithmeticWorkerBodyLabelledLambda.sorted_rename)
   ltac:(lift both normal ArithmeticHereditaryNormalSyntax.normal_rename) ltac:(lift both before ArithmeticRankedLookupInterfaces.grades_ren)).
 - eapply ArithmeticFactTransport.transport;[|exact tt0];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact nn];eqs.
 - eexists;exists R;split;[exact md|]. eapply ArithmeticFactTransport.transport;[|exact action];eqs.
 - intros N k ca cb ext gr;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose proof(ext _ e)as e1;cbn[rename_formula]in e1;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in e1.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in gr.
   rewrite !rename_term_comp in e1. exact(use N (fun j=>k(fh j)) (rn (fun v=>k(h v)) A)(rn (fun v=>k(h v)) B)ca cb (ArithmeticSourceStageSelection.compose _ _ _ _ _ both ext) e1 gr).
Qed.
Local Lemma at_context G Q n D E A B c i d j (same:derives G(Eq D E))(old:derives G(prices Q n D A B c i d j)):
 derives G(prices Q n E A B c i d j).
Proof.
 pose(ex:=ArithmeticBinaryConstructors.binary_equal G GExtend D A E A same (eq_reflexivity _ _)).
 apply and_intro;apply and_intro;[|exact(and_right _ _ _ (and_left _ _ _ old))| |exact(and_right _ _ _ (and_right _ _ _ old))].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ old))];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ old))];eqs.
Qed.
(** Original application inversion provides the formation of the old domain.
    A fresh observer for the callee's type supplies its literal normality. *)
Theorem at_original G X Y n D E U z g q L H cod c i d j fn x result o goal
 (Q:=ArithmeticSelectedStampWitness.obs X)
 (mq:derives G(conditions Q)) (my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (input:derives G(ArithmeticSourceBinderOffsets.input Q n D z U g q))
 (before:derives G(prices Y n D L H c i d j))
 (ctx:derives G(Eq E (xt D U)))
 (app0:derives G(ArithmeticOriginalApplicationOccurrences.origin X (Succ n)E fn x result o))
 (link:derives G(wk Zero(pi(pi L H)cod)(pi(o 0)(o 1))))
 (use:forall J f A B ca cb,mv G J f -> derives J(Eq(rn f(o 0))(pi A B)) ->
   derives J(prices (rm f Q)(Succ(rn f n))(rn f E) A B ca(rn f i)cb(rn f j)) ->
   derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(parts:=and_left _ _ _ (and_right _ _ _ app0)). pose(callee:=and_left _ _ _ parts).
 pose(formed:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ parts))).
 pose(dt:=and_right _ _ _ input). pose(binder:=and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ dt))(and_right _ _ _ dt)
   : derives G(sorted Q n D U g q)). pose(nd:=and_right _ _ _ (and_left _ _ _ dt)).
 eapply (ArithmeticFusedPathDeclarationProductSource.normals G Q (Succ n)E fn(o 0)(o 1)goal mq callee).
 intros J f P more mp nw _.
 eapply (ArithmeticDevelopedReadbackAgreement.together J (rm f Q) P Zero _ ltac:(lift more mq conditions_rename) mp).
 intros K h M later mm into ip _;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fh:=fun k=>h(f k)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later).
 pose proof(later _ nw)as wn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in wn.
 cbn[rename_term]in wn;repeat rewrite rename_term_comp in wn.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in into.
 pose proof(both _ link)as sh;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in sh.
 pose proof(both _ formed)as ty1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ty1.
 pose proof(both _ ctx)as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 assert (ty0:derives K(ty(rm fh Q)(Succ(rn fh n))(xt(rn fh D)(rn fh U))(rn fh(o 0))(unary TSort(rn fh(o 2))))) by
   (eapply ArithmeticFactTransport.transport;[|exact ty1];eqs).
 eapply (at_domain K (rm fh Q) M (rm fh Y)(rn fh n)(rn fh D)(rn fh U)(rn fh g)(rn fh q)(rn fh L)(rn fh H)(rn fh cod)
  (rn fh(o 0))(rn fh(o 1))(rn fh c)(rn fh i)(rn fh d)(rn fh j)(unary TSort (rn fh(o 2))) _
  ltac:(lift both mq conditions_rename) mm into ltac:(lift both my ArithmeticTypedSourceTransfer.models_rename)
  ltac:(lift both binder ArithmeticWorkerBodyLabelledLambda.sorted_rename) ltac:(lift both nd ArithmeticHereditaryNormalSyntax.normal_rename)
  ltac:(lift both before ArithmeticRankedLookupInterfaces.grades_ren) ty0
  (ArithmeticTypedSourceTransfer.auxiliary K (rm h P) M ArithmeticNormalizedProgram.Normal _ ip wn) sh).
 intros I k A B ca cb ext shape gr;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 cbn [rename_formula]in shape;rewrite rename_term_comp in shape.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in gr.
 pose proof(ext _ eq0)as eq1;cbn[rename_formula]in eq1;rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in eq1.
 pose(gr0:=at_context _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ eq1) gr).
 exact(use I (fun h=>k(fh h)) A B ca cb (ArithmeticSourceStageSelection.compose _ _ _ _ _ both ext) shape gr0).
Qed.

Local Abbreviation query:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive (ArithmeticDevelopedFilteredDeadline.grant ArithmeticFusedSelectedOperandLookup.motive)).
Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
(** Issue the two-price request at the registered neutral input.  Its
    construction precedes the sweep of that input. *)
Theorem at_key G X Y Z P w Qbook Ubook D0 V T oh th p base n D U z g q L H cod c i d j fn x result o ux mark gr flag t l
 (Q:=ArithmeticSelectedStampWitness.obs X)(s:=ArithmeticDevelopedPhysicalQueryMotive.address n base)
 (mq:derives G(conditions Q)) (my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (root:w 1=xt D U) (input:derives G(ArithmeticSourceBinderOffsets.input Q n D z U g q))
 (before:derives G(prices Y n D L H c i d j))
 (app0:derives G(ArithmeticOriginalApplicationOccurrences.origin X (Succ n)(s 1) fn x result o))
 (link:derives G(wk Zero(pi(pi L H)cod)(pi(o 0)(o 1))))
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Qbook Ubook D0 V T oh th))
 (addr:derives G(Eq(p 29)Qbook)) (width:derives G(Eq(p 30)(ArithmeticFusedSelectedQuerySource.cap X w)))
 (child:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w s x(o 12)ux mark(o 0)gr flag))
 (track:ArithmeticDevelopedRegisteredChildren.track G p(s 4)ux mark n t l) (level:derives G(Eq n(w 3)))
 (neutral:derives G(Not(head t))):
 derives G(ArithmeticFusedOccurrenceCopyRequests.key query true p n t l i j).
Proof.
 pose(row:=ArithmeticDevelopedSelectedPathContext.at_grant G X Z P w Qbook Ubook D0 V T oh th s p x(o 0)(o 12)ux mark gr flag n t l auth child track level).
 pose proof(and_left _ _ _ row)as ctx;rewrite root in ctx.
 assert(tab:derives G(ArithmeticFusedSelectedIndexedTable.book X Z P w Qbook)) by EAProofTactics.ProjectGet.get auth.
 eapply (at_original G X Y n D (s 1) U z g q L H cod c i d j fn x result o _ mq my input before ctx app0 link).
 intros J f A B ca cb more same amounts;unfold ArithmeticFusedOccurrenceCopyRequests.key;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose proof(more _ width)as wide;cbn[rename_formula]in wide;rewrite ArithmeticFusedSelectedQueryTable.cap_ren in wide.
 pose proof(more _ child)as reg;unfold s in reg;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in reg.
 pose proof(more _ neutral)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no.
 pose(k:=ArithmeticDevelopedClassifierOriginRight.neutral_child_key J(rx f X)(rn f Z)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)
   (rr f w)(rr f p)(ArithmeticDevelopedPhysicalQueryMotive.address (rn f n)(rr f base))(rn f x)(rn f(o 12))(rn f ux)(rn f mark)
   (rn f(o 0))(rn f gr)(rn f flag)(rn f n)(rn f t)(rn f l)A B ca(rn f i)cb(rn f j)(rn f Qbook) (more _ addr) wide
   ltac:(lift more tab ArithmeticFusedSelectedIndexedTable.book_ren) reg
   (ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ more track) (more _ level) same amounts no).
 exact k.
Qed.

(** Read the answer at the actual successor label of the same child. *)
Theorem at_child G X Y Z P w Qbook Ubook D0 V T oh th p base n D U z g q L H cod c i d j fn x result o ux mark gr flag t l y label
 (Q:=ArithmeticSelectedStampWitness.obs X)(s:=ArithmeticDevelopedPhysicalQueryMotive.address n base)
 (mq:derives G(conditions Q)) (my:derives G(ArithmeticTypedSourceTransfer.models Y))
 (root:w 1=xt D U) (input:derives G(ArithmeticSourceBinderOffsets.input Q n D z U g q))
 (before:derives G(prices Y n D L H c i d j))
 (app0:derives G(ArithmeticOriginalApplicationOccurrences.origin X (Succ n)(s 1) fn x result o))
 (link:derives G(wk Zero(pi(pi L H)cod)(pi(o 0)(o 1))))
 (auth:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Qbook Ubook D0 V T oh th))
 (addr:derives G(Eq(p 29)Qbook)) (width:derives G(Eq(p 30)(ArithmeticFusedSelectedQuerySource.cap X w)))
 (child:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w s x(o 12)ux mark(o 0)gr flag))
 (track:ArithmeticDevelopedRegisteredChildren.track G p(s 4)ux mark n t l) (level:derives G(Eq n(w 3)))
 (neutral:derives G(Not(head t))) (reply:derives G(ArithmeticFusedOccurrenceCopyMotive.answers query p n t l y label))
 (bi:derives G(Le i(rank p))) (bj:derives G(Le j(rank p))) (literal:derives G(head y)):
 derives G(read(pars p)n y label i j).
Proof.
 pose(k:=at_key G X Y Z P w Qbook Ubook D0 V T oh th p base n D U z g q L H cod c i d j fn x result o ux mark gr flag t l
   mq my root input before app0 link auth addr width child track level neutral).
 exact(imp_elim _ _ _ (ArithmeticFusedOccurrenceCopyRequests.use _ _ _ _ _ _ _ _ _ _ _ reply bi bj k) literal).
Qed.

Local Lemma depth_input G Q n m D z U g q (same:derives G(Eq n m))
 (old:derives G(ArithmeticSourceBinderOffsets.input Q n D z U g q)):
 derives G(ArithmeticSourceBinderOffsets.input Q m D z U g q).
Proof.
 pose(tz:=and_left _ _ _ old). pose(su:=and_left _ _ _ (and_right _ _ _ old)).
 apply and_intro;[apply and_intro|apply and_intro;[apply and_intro|exact(and_right _ _ _ (and_right _ _ _ old))]].
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ tz)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ tz)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ su)];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ su)];eqs.
Qed.
Local Lemma named_domain G k u L H B W C (shape:derives G(Eq u(pi L H)))(old:derives G(wk k(pi u B)(pi W C))):
 derives G(wk k(pi(pi L H)B)(pi W C)).
Proof.
 eapply ArithmeticDevelopedCertifiedShift.open_witness;[exact old|].
 intros J f R more data;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in *.
 pose proof(more _ shape) as eq0;cbn[rename_formula]in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 pose(eq1:=ArithmeticBinaryConstructors.binary_equal J TPi (rn f u)(rn f B)(pi(rn f L)(rn f H))(rn f B) eq0 (eq_reflexivity _ _)).
 eapply ArithmeticDevelopedCertifiedShift.record;[exact(and_left _ _ _ data)|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ data)];eqs.
Qed.

(** The selected callee and its signed declaration provide the product shift
    when the original replacement domain has the requested product shape. *)
Theorem at_hit G X Y Z P w I U D V C oh th p base grid (v o:nat->term) g q L H c i d j fn x result uf lf ux mark gr flag
 (Q:=ArithmeticSelectedStampWitness.obs X)(n:=v 0)(s:=ArithmeticDevelopedPhysicalQueryMotive.address n base)
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w I U D V C oh th))
 (law:derives G(ArithmeticDevelopedDeclarationPolicy.law X w V)) (zero:w 4=Zero) (root:w 1=xt D V)
 (input:derives G(ArithmeticSourceBinderOffsets.input Q (w 3) D (w 5) V g q))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y)) (prices0:derives G(prices Y n D L H c i d j)) (shape:derives G(Eq(v 7)(pi L H)))
 (machine:derives G(ArithmeticLiftedPassAgreementEffects.valid grid))
 (step:derives G(ArithmeticLiftedPassCases.observations grid ArithmeticLiftedPassProgram.Beta v))
 (orig:derives G(ArithmeticOriginalApplicationOccurrences.origin X (Succ n)(s 1) fn x result o))
 (left:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w s fn(o 10)uf lf(pi(o 0)(o 1))(o 9)(o 11)))
 (right:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w s x(o 12)ux mark(o 0)gr flag))
 (lt:ArithmeticDevelopedRegisteredChildren.track G p(s 4)uf lf n(v 1)(v 3))
 (rt:ArithmeticDevelopedRegisteredChildren.track G p(s 4)ux mark n(v 2)(v 4))
 (chosen:derives G(ArithmeticFusedOccurrenceCopyChoice.picked (ArithmeticFusedSelectedQuerySource.box w)(s 3)fn))
 (level:derives G(Eq n(w 3))) (addr:derives G(Eq(p 29)I)) (width:derives G(Eq(p 30)(ArithmeticFusedSelectedQuerySource.cap X w)))
 (neutral:derives G(Not(head(v 2)))):
 derives G(ArithmeticFusedOccurrenceCopyRequests.key query true p n(v 2)(v 4)i j).
Proof.
 pose(mq:=and_left _ _ _ (and_right _ _ _ grant)).
 pose(src:=depth_input G Q (w 3)n D (w 5)V g q (symmetry _ _ _ level) input).
 eapply (ArithmeticDevelopedRegisteredInputTyping.selected_declaration G X Z P w I U D V C oh th base p grid v o fn x result uf lf _
   grant law level machine step orig left lt chosen).
 intros J f cod code value more rep sh formed;unfold ArithmeticFusedOccurrenceCopyRequests.key;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 rewrite zero in sh.
 pose proof(more _ shape)as lam;cbn[rename_formula]in lam;rewrite ArithmeticBinaryConstructors.binary_rename in lam.
 pose(link:=named_domain J Zero (rn f(v 7))(rn f L)(rn f H)cod(rn f(o 0))(rn f(o 1)) lam sh).
 pose proof(more _ grant)as grant1;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in grant1.
 pose proof(more _ orig)as orig1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren in orig1.
 pose proof(more _ right)as right1;unfold s in right1;rewrite ArithmeticDevelopedPhysicalCopyRules.addr_reg_ren in right1.
 pose proof(more _ neutral)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no.
 pose proof(more _ width)as wide;cbn[rename_formula]in wide;rewrite ArithmeticFusedSelectedQueryTable.cap_ren in wide.
 eapply (at_key J (rx f X)(rm f Y)(rn f Z)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(rr f w)(rn f I)(rn f U)(rn f D)(rn f V)(rn f C)(rn f oh)(rn f th)
   (rr f p)(rr f base)(rn f n)(rn f D)(rn f V)(rn f(w 5))(rn f g)(rn f q)(rn f L)(rn f H)cod(rn f c)(rn f i)(rn f d)(rn f j)
   (rn f fn)(rn f x)(rn f result)(rr f o)(rn f ux)(rn f mark)(rn f gr)(rn f flag)(rn f(v 2))(rn f(v 4))
   ltac:(lift more mq conditions_rename) ltac:(lift more my ArithmeticTypedSourceTransfer.models_rename)).
 - change (rn f(w 1)=xt(rn f D)(rn f V));rewrite root,ArithmeticBinaryConstructors.binary_rename;reflexivity.
 - lift more src ArithmeticSourceBinderOffsets.input_ren.
 - lift more prices0 ArithmeticRankedLookupInterfaces.grades_ren.
 - exact orig1.
 - exact link.
 - exact grant1.
 - exact (more _ addr).
 - exact wide.
 - exact right1.
 - exact (ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ more rt).
 - exact (more _ level).
 - exact no.
Qed.

End ArithmeticDevelopedRootPrice.
Print Assumptions ArithmeticDevelopedRootPrice.at_product.
Print Assumptions ArithmeticDevelopedRootPrice.at_domain.
Print Assumptions ArithmeticDevelopedRootPrice.at_original.
Print Assumptions ArithmeticDevelopedRootPrice.at_child.
Print Assumptions ArithmeticDevelopedRootPrice.at_hit.
Print Assumptions ArithmeticDevelopedRootPrice.at_key.
