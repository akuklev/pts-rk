(** A typed, normal, non-lambda argument at the actual beta produces the
    lower typing row. The literal contractum fixes the subject read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticCapturedLiteralEntry ArithmeticCapturedBinderRows ArithmeticCapturedLowerEntry ArithmeticFusedMarkedCalleeHistory ArithmeticFusedRetainedCalleeFormation ArithmeticFusedCompactVariableOrigin
 ArithmeticFusedZeroSelection ArithmeticTermTowerBounds ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticDevelopedNeutralRows ArithmeticProjectedClassifierHistory ArithmeticSubstitutionCrossModel ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticParallelPassBounds
 ArithmeticTypedSourcePackets ArithmeticNeutralClassifierReadback ArithmeticRankedLookupInterfaces.
Module ArithmeticDevelopedPhysicalNeutralLower.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation body:=ArithmeticFusedRetainedCalleeFormation.body_fields. Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac no_lam m H:=let v:=fresh in pose proof(m _ H)as v;unfold Not in v;cbn[rename_formula]in v;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in v;exact v.
Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma diagonal G P Q n a t Z (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (na:derives G(nf P n a))(nt:derives G(nf Q(Succ n)t))(nl:derives G(Not(lam a)))
 (go:forall J f K y d,mv G J f->derives J(conditions K)->derives J(row K(rn f n)Zero(rn f a)(rn f t)y d y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(v:=sum[n;a;t]). eapply(ArithmeticSourceModelWitnesses.with_model G(it 306 v));intros J f R N T A m _ _ _ _ mk;rewrite ArithmeticTermTowerBounds.iterate_rename in mk.
 pose(K:=ArithmeticTypedModelSyntax.instance(it 306(rn f v))R N T A).
 eapply(ArithmeticDevelopedNeutralRows.fixed J K(rename_parameters f Q)(rename_parameters f P)(rn f v)(rn f n)Zero(rn f a)(rn f t)_ mk
  ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)ltac:(lift m na ArithmeticHereditaryNormalSyntax.normal_rename)
  ltac:(lift m nt ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(no_lam m nl)(zero _ _)).
 - apply(m(Le n v));unfold v;ArithmeticFusedZeroSelection.pick.
 - apply(m(Le a v));unfold v;ArithmeticFusedZeroSelection.pick.
 - apply(m(Le t v));unfold v;ArithmeticFusedZeroSelection.pick.
 - apply ArithmeticTypedModelSyntax.syntax_cover.
 - apply ArithmeticTypedModelSyntax.normal_cover.
 - intros L g y d ext read0;rewrite ArithmeticDomainSyntax.rename_formula_comp;cbn[rename_term]in read0;rewrite !rename_term_comp in read0.
   eapply(go L _ (rename_parameters g K)y d(join _ _ _ _ _ m ext));[lift ext mk conditions_rename|exact read0].
Qed.

Definition output G n D a A t B ca i cb j y Z:=forall J f M c x h u k,mv G J f->derives J(conditions M)->
 derives J(lower M(slots(rn f n)(rn f D)(rn f a)(rn f A)(rn f B)(rn f y)c(rn f ca)(rn f i)(rn f cb)(rn f j))(rn f t)x h u k)->
 derives J(ty M(rn f n)(rn f D)(rn f y)c)->derives J(rename_formula f Z).
Lemma output_up G J f n D a A t B ca i cb j y Z (m:mv G J f)(go:output G n D a A t B ca i cb j y Z):
 output J(rn f n)(rn f D)(rn f a)(rn f A)(rn f t)(rn f B)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f y)(rename_formula f Z).
Proof.
 intros L g M c x h u k ext mm r ty0;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in r;repeat rewrite rename_term_comp in ty0.
 exact(go L _ M c x h u k(join _ _ _ _ _ m ext)mm r ty0).
Qed.
Lemma assemble G P Q S T n D a A t B ca i cb j y c h k Z (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (ms:derives G(conditions S))(mt:derives G(conditions T))(formed:derives G(body P n D A t B ca i cb j))(arg:derives G(typed Q n D a A))
 (nl:derives G(Not(lam a)))(subj:derives G(row S n Zero a t y h y))(cls:derives G(row T n Zero a B c k c))
 (go:output G n D a A t B ca i cb j y Z):derives G Z.
Proof.
 pose(s:=slots n D a A B y c ca i cb j).
 eapply(ArithmeticFusedMarkedCalleeHistory.from_reads G P Q S T s t y h c k Z mp mq ms mt formed arg subj cls).
 apply ArithmeticFusedMarkedCalleeHistory.consume;[apply imp_intro,false_elim;eapply imp_elim;[apply under;exact nl|apply here]|].
 intros L f M x d u e ext mm r dst.
 eapply(go L f M(rn f c)x d u e ext mm);[|exact dst].
 exact r.
Qed.
Theorem at_contractum G P Q n D a A t B ca i cb j y W R Z (mp:derives G(conditions P))(mq:derives G(conditions Q))
 (formed:derives G(body P n D A t B ca i cb j))(arg:derives G(typed Q n D a A))(nl:derives G(Not(lam a)))
 (model0:derives G(model W R(Succ W)))(actual:derives G(fact R(Succ W)Substitute[Zero;a;t;y]))
 (go:output G n D a A t B ca i cb j y Z):derives G Z.
Proof.
 eapply(diagonal G Q P n a t Z mq mp(and_right _ _ _ arg)(and_right _ _ _ (and_right _ _ _ formed))nl).
 intros J f S v h more ms subject.
 pose proof(more _ actual)as actual0;rewrite fact_rename in actual0;cbn[map rename_term]in actual0.
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique J(syntax_bound S)(syntax_table S)(rn f W)(rn f R)Zero(rn f a)(rn f t)v(rn f y)
   (original_model _ _ ms)ltac:(lift more model0 model_rename)(and_left _ _ _ subject)actual0).
 assert(rs:derives J(row S(rn f n)Zero(rn f a)(rn f t)(rn f y)h(rn f y))).
 { apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ subject)| |exact(and_right _ _ _ subject)];repeat first[split|exact tt|apply eq_reflexivity|exact eq0]. }
 pose(P0:=rename_parameters f P);pose(Q0:=rename_parameters f Q).
 pose proof(more _ formed)as orig;rewrite ArithmeticFusedRetainedCalleeFormation.body_ren in orig.
 eapply(ArithmeticProjectedClassifierHistory.origin J P0(Succ(rn f n))(binary GExtend(rn f D)(rn f A))(rn f t)(rn f B)_
  (ArithmeticTypedSourceTransfer.joint _ _ ltac:(lift more mp conditions_rename))(and_left _ _ _ (and_right _ _ _ orig))).
 intros K g H ext mh norm. pose(fg:=fun l=>g(f l));pose(both:=join _ _ _ _ _ more ext).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;cbn[rename_term]in norm;rewrite !rename_term_comp in norm.
 eapply(diagonal K(rename_parameters fg Q)H(rn fg n)(rn fg a)(rn fg B)_ ltac:(lift both mq conditions_rename)mh
  ltac:(lift both (and_right _ _ _ arg) ArithmeticHereditaryNormalSyntax.normal_rename)norm ltac:(no_lam both nl)).
 intros L l T c k last mt cls;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in cls.
 pose(all0:=join _ _ _ _ _ both last);pose(ff:=fun z=>l(fg z)).
 pose proof(last _ (ext _ rs))as rr;rewrite !ArithmeticCapturedBinderRows.row_ren in rr;cbn[rename_term]in rr;rewrite !rename_term_comp in rr.
 eapply(assemble L(rename_parameters ff P)(rename_parameters ff Q)(rename_parameters l(rename_parameters g S))T(rn ff n)(rn ff D)(rn ff a)(rn ff A)(rn ff t)(rn ff B)
 (rn ff ca)(rn ff i)(rn ff cb)(rn ff j)(rn ff y)c _ k _);[lift all0 mp conditions_rename|lift all0 mq conditions_rename|
 pose proof(last _ (ext _ ms))as mc;rewrite !conditions_rename in mc;exact mc|exact mt|lift all0 formed ArithmeticFusedRetainedCalleeFormation.body_ren|
 lift all0 arg ArithmeticFusedCompactVariableOrigin.typed_ren|no_lam all0 nl|exact rr|exact cls|exact(output_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ all0 go)].
Qed.
End ArithmeticDevelopedPhysicalNeutralLower.
Print Assumptions ArithmeticDevelopedPhysicalNeutralLower.at_contractum.
