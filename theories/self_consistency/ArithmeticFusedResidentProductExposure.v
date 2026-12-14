(** Expose the actual product components, their grades and read scripts
    at a physical firing, for either destination checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets
 ArithmeticFusedResidentProductBody ArithmeticFusedResidentOperandReads ArithmeticFusedPathDeclarationSquarePrice ArithmeticTermTowerBounds
 ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourceProductTyping ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders
 ArithmeticFusedCalleeProductRead ArithmeticFusedCalleeReadNormal ArithmeticCallBounds ArithmeticPairDeductions ArithmeticMaximumFunctionality
 ArithmeticBetaProductTyping ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNormalizedFacts
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedResidentSortReturn ArithmeticNeutralClassifierReadback ArithmeticTreeDeductions ArithmeticTypedSortRule
 ArithmeticTypingContext ArithmeticFusedOperandBranches ArithmeticRankedLookupInterfaces ArithmeticFusedResidentBoundVariable ArithmeticSourceModelWitnesses ArithmeticFusedResidentProductLeaves ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedResidentProductExposure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation fund:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields. Local Abbreviation reads:=ArithmeticFusedResidentOperandReads.readings.
Local Abbreviation cert:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation receipt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac size1 m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.


Local Abbreviation leaf:=ArithmeticFusedResidentProductLeaves.leaf. Local Abbreviation family:=ArithmeticFusedResidentProductLeaves.family.
Local Abbreviation leaf_ren:=ArithmeticFusedResidentProductLeaves.leaf_ren. Local Abbreviation family_ren:=ArithmeticFusedResidentProductLeaves.family_ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition handler G Z M variable codvar v n D ar ann c x h y name sort:=
 forall J g p U V ci a ai b bi,mv G J g->let K:=rename_parameters g M in
 derives J(num K(rn g c)ci)->derives J(Le ci(rn g v))->
 derives J(fields K false(rn g n)Zero(rn g ar)U V(rn g x)(rn g h)(rn g y)p)->
 derives J(Eq U(leaf variable(rn g name)))->derives J(Eq V(leaf codvar(rn g sort)))->
 derives J(comp K(Succ(rn g n))(xt(rn g D)(rn g ann))U V ci a ai b bi)->derives J(rename_formula g Z).
Lemma carry_handler G Z M variable codvar v n D ar ann c x h y name sort J g (m:mv G J g)
 (go:handler G Z M variable codvar v n D ar ann c x h y name sort):
 handler J(rename_formula g Z)(rename_parameters g M)variable codvar(rn g v)(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g c)(rn g x)(rn g h)(rn g y)(rn g name)(rn g sort).
Proof. intros L f p U V ci a ai b bi more K nr bd obs sl sr parts;unfold K in *.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.ArithmeticCapturedBetaEndpoint.model_comp in nr,obs,parts.
 repeat rewrite rename_term_comp in nr. repeat rewrite rename_term_comp in obs. repeat rewrite rename_term_comp in parts.
 repeat rewrite rename_term_comp in bd. repeat rewrite rename_term_comp in sl. repeat rewrite rename_term_comp in sr.
 exact(go L _ p U V ci a ai b bi(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)nr bd obs sl sr parts).
Qed.
Lemma fold_rows G variable codvar Z M v n D ar ann U V c ci x h y name sort
 (mm:derives G(conditions M))
 (number:derives G(num M c ci))(cc:derives G(Le c v))
 (op:derives G(row M n Zero ar(pi U V)x h y))
 (sl:derives G(Eq U(leaf variable name)))(sr:derives G(Eq V(leaf codvar sort))) a ai b bi
 (parts:derives G(comp M(Succ n)(xt D ann)U V ci a ai b bi))(go:handler G Z M variable codvar v n D ar ann c x h y name sort):derives G Z.
Proof.
 pose(small:=transitive _ _ _ _ (ArithmeticTypedSortRule.numeral_value G _ _ c ci(original_model _ _ mm)number)cc).
 eapply(ArithmeticCapturedPairedBinders.one G M false n Zero ar(pi U V)U V x h y _ mm(eq_reflexivity _ _)op).
 intros J g p m obs.
 pose proof(m _ sl)as l;cbn[rename_formula]in l;rewrite leaf_ren in l.
 pose proof(m _ sr)as r;cbn[rename_formula]in r;rewrite leaf_ren in r.
 pose proof(m _ parts)as src;rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename in src.
 exact(go J g p(rn g U)(rn g V)(rn g ci)(rn g a)(rn g ai)(rn g b)(rn g bi)m
 ltac:(unfold num in number;lift m number fact_rename)(m _ small)obs l r src).
Qed.
Lemma fold_grade G variable codvar Z M v n D ar ann c ci x h y name sort (t:=family variable codvar name sort)
 (mm:derives G(conditions M))
 (number:derives G(num M c ci))(cc:derives G(Le c v))
 (op:derives G(row M n Zero ar t x h y))
 (source:derives G(typed M(Succ n)(xt D ann)t(srt c)))(go:handler G Z M variable codvar v n D ar ann c x h y name sort):derives G Z.
Proof.
 eapply(ArithmeticBetaProductTyping.at_sort G M(Succ n)(xt D ann)(leaf variable name)(leaf codvar sort)(srt c)c ci _ mm
 (and_right _ _ _ source)(and_left _ _ _ source)(eq_reflexivity _ _)number).
 intros J g a ai b bi m parts.
 rewrite ArithmeticBinaryConstructors.binary_rename,!leaf_ren in parts.
 pose proof(m _ op)as rd;unfold t in rd;rewrite ArithmeticCapturedBinderRows.row_ren,family_ren in rd.
 exact(fold_rows J variable codvar(rename_formula g Z)(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g ar)(rn g ann)(leaf variable(rn g name))(leaf codvar(rn g sort))(rn g c)(rn g ci)
 (rn g x)(rn g h)(rn g y)(rn g name)(rn g sort)ltac:(lift m mm conditions_rename)

 ltac:(unfold num in number;lift m number fact_rename)(m _ cc)
 rd(eq_reflexivity _ _)(eq_reflexivity _ _)a ai b bi parts(carry_handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m go)).
Qed.

Theorem fold_family G variable codvar Z M v n D ar ann t B ca av cb bv c x h y name sort
 (mm:derives G(conditions M))
 (cc:derives G(Le c v))
 (op:derives G(row M n Zero ar t x h y))(shape:derives G(Eq t(family variable codvar name sort)))
 (cal:derives G(cert M n D ann t B ca av cb bv))(cls:derives G(receipt M n ar B(srt c)))(go:handler G Z M variable codvar v n D ar ann c x h y name sort):derives G Z.
Proof.
 pose(tag:=ArithmeticFusedResidentProductBody.original G M n D ar ann t B ca av cb bv c _ _ mm cal cls shape).
 pose(old:=and_right _ _ _ (and_right _ _ _ cal)).
 assert(formed:derives G(typed M(Succ n)(xt D ann)(family variable codvar name sort)(srt c))).
 {apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old)| |exact(and_right _ _ _ old)];eqs. }

 pose(rd:=ArithmeticFusedOperandBranches.change_row _ _ _ _ _ _ _ _ _ _ shape op).
 eapply(ArithmeticBetaProductTyping.sort G M(Succ n)(xt D ann)(leaf variable name)(leaf codvar sort)(srt c)_ mm(and_left _ _ _ formed)).
 intros J g s i m eq0 number.
 rewrite ArithmeticArgumentPruning.unary_rename in eq0.
 pose(code:=symmetry _ _ _ (ArithmeticTreeDeductions.unary_injective _ _ _ _ eq0)).
 assert(num0:derives J(num(rename_parameters g M)(rn g c)i))by(eapply ArithmeticFactTransport.transport;[|exact number];eqs).
 pose proof(m _ rd)as read0;rewrite ArithmeticCapturedBinderRows.row_ren,family_ren in read0.
 pose proof(m _ formed)as src;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,family_ren,ArithmeticArgumentPruning.unary_rename in src.
 exact(fold_grade J variable codvar(rename_formula g Z)(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g ar)(rn g ann)(rn g c)i(rn g x)(rn g h)(rn g y)(rn g name)(rn g sort)
 ltac:(lift m mm conditions_rename)
 num0(m _ cc)
 read0 src(carry_handler _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m go)).
Qed.
End ArithmeticFusedResidentProductExposure.
Print Assumptions ArithmeticFusedResidentProductExposure.fold_family.
