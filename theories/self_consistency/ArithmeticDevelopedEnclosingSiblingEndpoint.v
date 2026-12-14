(** At two successive variable-headed enclosing calls, both physical
    arguments may reduce. Each supplied ReadN refers to its own raw
    substitution. Instantiate the second strict predecessor at the sibling's
    original classifier grade and pay the actual second binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticNormalizedProgram ArithmeticFusedCompactVariableOrigin ArithmeticFusedExposedCalleeRow ArithmeticFusedReturnGradeInduction
 ArithmeticDevelopedEnclosingContinuation ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedSignedEnclosingReturn ArithmeticFusedFixedStandardRead ArithmeticLiftedPassAgreementEffects ArithmeticWorkerBodyParallelProgram
 ArithmeticCapturedBetaEndpoint ArithmeticFusedSymbolicLambdaReturn
 ArithmeticDevelopedEnclosingOperandEndpoint ArithmeticDevelopedEnclosingSecondOperand ArithmeticDevelopedNeutralRows ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticDevelopedEnclosingOperandTyping ArithmeticDevelopedEnclosingNestedBinder ArithmeticDevelopedEnclosingVariablePayment ArithmeticDevelopedParentCallee
 ArithmeticDevelopedEnclosingSiblingCall ArithmeticFusedCalleeReadNormal ArithmeticTypedSourcePackets ArithmeticFusedCalleeReceipt ArithmeticDevelopedEnclosingApplicationPayment ArithmeticSourceSubstitutionReadbackPrice ArithmeticTermTowerBounds ArithmeticFusedRetainedCalleeFormation ArithmeticRankedLookupInterfaces ArithmeticFusedZeroHead ArithmeticFusedZeroSelection
 ArithmeticSourceBinderOffsets ArithmeticCapturedBinderRows ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEnclosingPayment
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCapturedLowerEntry ArithmeticBinderSkeletonCertified.
Module ArithmeticDevelopedEnclosingSiblingEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp). Local Abbreviation vt:=(unary TVar).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation inp:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation cfg:=ArithmeticTypedSourceTransfer.models. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation space:=ArithmeticFusedExposedCalleeRow.space. Local Abbreviation budget:=ArithmeticDevelopedEnclosingOperandTyping.budget.
Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation raw Q p xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))p xs).
Local Abbreviation form:=ArithmeticFusedRetainedCalleeFormation.body_fields. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation inst:=ArithmeticTypedModelSyntax.instance. Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation purchase:=ArithmeticDevelopedEnclosingVariablePayment.purchase. Local Abbreviation product:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Abbreviation size:=ArithmeticDevelopedEnclosingSecondOperand.size.
Local Abbreviation capacity:=ArithmeticDevelopedEnclosingSecondOperand.capacity.
Local Abbreviation capacity_ren:=ArithmeticDevelopedEnclosingSecondOperand.capacity_ren.
Local Lemma typed_up G M H n D a T (mh:derives G(inc M H))(src:derives G(typed M n D a T)):derives G(typed H n D a T).
Proof. apply and_intro;[eapply(ArithmeticTypedSourceTransfer.auxiliary G M H ArithmeticNormalizedProgram.Typing _ mh);exact(and_left _ _ _ src)|
 eapply(ArithmeticTypedSourceTransfer.auxiliary G M H ArithmeticNormalizedProgram.Normal _ mh);exact(and_right _ _ _ src)]. Qed.

Theorem at_fields G M N Q P T n D A V i u B ca ia cb ib parent L t Y raw2 e (w:=size M N)
 (mm:derives G(conditions M))(mn:derives G(cfg N))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pt:derives G(inc P T))
 (cash:derives G(space(capacity M N Q)P))(nv:derives G(typed N n D V A))(na:derives G(nf M n A))
 (body:derives G(form M n D A(app(vt i)u)B ca ia cb ib))(hit:derives G(raw Q Natural[i;Zero]))(shape:derives G(Eq V(lam L t)))
 (kid:derives G(row Q n Zero V u raw2 e Y))(ih:derives G(prior P T parent))(strict:derives G(Le(Succ ia)parent)):derives G(typed T n D Y L).
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J f R S0 S1 S2 m _ _ _ _ mh. rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose(H:=inst(rn f w)R S0 S1 S2).
 assert(include0:forall C,derives G(cfg C)->derives G(Le(syntax_bound C)w)->derives G(Le(normal_bound C)w)->derives J(inc(rename_parameters f C)H)).
 {intros C mc bs bn;apply and_intro;[lift m mc ArithmeticTypedSourceTransfer.models_rename|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mh)|apply and_intro]];
 eapply transitive;[exact(m _ bs)|apply ArithmeticTypedModelSyntax.syntax_cover|exact(m _ bn)|apply ArithmeticTypedModelSyntax.normal_cover]. }
 pose(s:=include0 M (ArithmeticTypedSourceTransfer.joint _ _ mm)ltac:(unfold w,size;ArithmeticFusedZeroSelection.pick)ltac:(unfold w,size;ArithmeticFusedZeroSelection.pick)).
 pose(v:=include0 N mn ltac:(unfold w,size;ArithmeticFusedZeroSelection.pick)ltac:(unfold w,size;ArithmeticFusedZeroSelection.pick)).
 pose proof(m _ body)as bf;rewrite ArithmeticFusedRetainedCalleeFormation.body_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in bf.
 pose(gr:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ s(and_left _ _ _ bf)).
 pose(sub:=and_right _ _ _ bf).
 pose(tr:=typed_up _ _ _ _ _ _ _ s sub).
 pose(tv:=typed_up _ _ _ _ _ _ _ v ltac:(lift m nv ArithmeticFusedCompactVariableOrigin.typed_ren)).
 assert(src:derives J(inp H(rn f n)(rn f D)(rn f V)(rn f A)(rn f ca)(rn f ia))).
 {pose(domain:=and_left _ _ _ gr);apply and_intro;[exact tv|apply and_intro;[apply and_intro;[exact(and_left _ _ _ domain)|
 eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ s);lift m na ArithmeticHereditaryNormalSyntax.normal_rename]|exact(and_right _ _ _ domain)]]. }
 pose proof(m _ cash)as enough;rewrite ArithmeticFusedExposedCalleeRow.space_ren,capacity_ren in enough.
 eapply(ArithmeticDevelopedEnclosingOperandEndpoint.at_body J H(rename_parameters f Q)(rename_parameters f P)(rename_parameters f T)(rn f parent)
 (rn f n)(rn f D)(rn f A)(rn f V)(rn f i)(rn f u)(rn f B)(rn f ca)(rn f ia)(rn f L)(rn f t)(rn f Y)(rn f raw2)(rn f e)
 mh ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)ltac:(lift m pt ArithmeticTypedSourceTransfer.includes_rename)enough src
 (and_left _ _ _ tr)(and_right _ _ _ tr)
 ltac:(pose proof(m _ shape)as z;cbn[rename_formula]in z;rewrite ArithmeticBinaryConstructors.binary_rename in z;exact z)
 ltac:(lift m hit fact_rename)ltac:(lift m kid ArithmeticCapturedBinderRows.row_ren)ltac:(lift m ih ArithmeticFusedReturnGradeInduction.prior_ren)(m _ strict)).
Qed.
Theorem at_sibling G M N Q P T n D z S0 grade parent A V i u L t Y raw2 e (b:=app(vt i)u)
 (mm:derives G(conditions M))(mn:derives G(cfg N))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pt:derives G(inc P T))
 (cash:derives G(space(capacity M N Q)P))(original:derives G(inp M n D z S0 grade parent))(zs:derives G(Eq z(lam A b)))
 (nv:derives G(typed N n D V A))(hit:derives G(raw Q Natural[i;Zero]))(shape:derives G(Eq V(lam L t)))
 (kid:derives G(row Q n Zero V u raw2 e Y))(ih:derives G(prior P T parent)):derives G(typed T n D Y L).
Proof.
 assert(nz:derives G(nf M n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ original))];eqs).
 pose(na:=ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.LamNode n A b mm nz).
 eapply(ArithmeticDevelopedParentCallee.declaration G M n D z S0 grade parent A b _ mm original zs).
 intros J f B ca ia cb ib m _ grade0 body;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 unfold b in body;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in body.
 pose proof(m _ cash)as enough;rewrite ArithmeticFusedExposedCalleeRow.space_ren,capacity_ren in enough.
 exact(at_fields J(rename_parameters f M)(rename_parameters f N)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f T)
 (rn f n)(rn f D)(rn f A)(rn f V)(rn f i)(rn f u)B ca ia cb ib(rn f parent)(rn f L)(rn f t)(rn f Y)(rn f raw2)(rn f e)
 ltac:(lift m mm conditions_rename)ltac:(lift m mn ArithmeticTypedSourceTransfer.models_rename)ltac:(lift m mq conditions_rename)
 ltac:(lift m mp conditions_rename)ltac:(lift m pt ArithmeticTypedSourceTransfer.includes_rename)enough
 ltac:(lift m nv ArithmeticFusedCompactVariableOrigin.typed_ren)ltac:(lift m na ArithmeticHereditaryNormalSyntax.normal_rename)body
 ltac:(lift m hit fact_rename)ltac:(pose proof(m _ shape)as z0;cbn[rename_formula]in z0;rewrite ArithmeticBinaryConstructors.binary_rename in z0;exact z0)
 ltac:(lift m kid ArithmeticCapturedBinderRows.row_ren)ltac:(lift m ih ArithmeticFusedReturnGradeInduction.prior_ren)(and_left _ _ _ grade0)).
Qed.

(** A lambda endpoint of the second right-child row would force the
    immediately nested product domain itself to be a product. *)
Theorem at_nonlambda G N T n D V A L t Y L0 K0 (mn:derives G(cfg N))(mt:derives G(cfg T))
 (nv:derives G(typed N n D V A))(vs:derives G(Eq V(lam L t)))(ty:derives G(typed T n D Y L))
 (prod0:derives G(Eq A(binary TPi L0 K0)))(terminal:derives G(Not(product L0))):derives G(Not(lambda Y)).
Proof.
 eapply(ArithmeticDevelopedEnclosingNestedBinder.at_typed G N n D V A L t _ mn nv vs).
 intros J f H K ca ia cb ib m mh fields.
 pose proof(m _ prod0)as prod1;cbn[rename_formula]in prod1;rewrite ArithmeticBinaryConstructors.binary_rename in prod1.
 pose(eq:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ (and_left _ _ _ fields))prod1)).
 pose proof(m _ ty)as typed0;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in typed0.
 assert(typed1:derives J(typed(rename_parameters f T)(rn f n)(rn f D)(rn f Y)(rn f L0))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ typed0)];eqs|exact(and_right _ _ _ typed0)]. }
 cbn[Not rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 apply imp_intro;pose(B:=lambda(rn f Y)::J).
 eapply imp_elim;[apply under;pose proof(m _ terminal)as h;cbn[Not rename_formula]in h;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in h;exact h|].
 exact(ArithmeticDevelopedEnclosingNestedBinder.at_product B(rename_parameters f T)(rn f n)(rn f D)(rn f Y)(rn f L0)
  (under _ _ _ ltac:(lift m mt ArithmeticTypedSourceTransfer.models_rename))(under _ _ _ typed1)(here _ _)).
Qed.

Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation w0:=ArithmeticDevelopedEnclosingVariablePayment.reserve.
Local Abbreviation fund:=ArithmeticDevelopedEnclosingSiblingCall.funding. Local Abbreviation base:=ArithmeticDevelopedEnclosingVariablePayment.base.
Local Abbreviation read0:=ArithmeticTypedSourcePackets.read.
Local Opaque ArithmeticTermTowerBounds.iterate.

(** The right endpoint is normal in the actual payer after its observed read.
    Substitution of this nonlambda into the actual exposed body is paid there. *)
Lemma at_neutral G Q R n V L t raw0 e Y (v:=w0 Q V)
 (mq:derives G(conditions Q))(mr:derives G(conditions R))(nv:derives G(nf Q n V))(vs:derives G(Eq V(lam L t)))
 (seen:derives G(read0 Q n raw0 e Y))(nl:derives G(Not(lambda Y)))
 (sy:derives G(Le(it 306 v)(syntax_bound R)))(au:derives G(Le(it 306 v)(normal_bound R))):purchase G R n Y t.
Proof.
 assert(head:derives G(nf Q n(lam L t)))by(eapply ArithmeticFactTransport.transport;[|exact nv];eqs).
 pose(nt:=ArithmeticFusedZeroHead.second G Q ArithmeticBinaryConstructors.LamNode n L t mq head).
 assert(bv:derives G(Le t V))by(eapply right_equality;[apply symmetry;exact vs|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound]).
 assert(bn:derives G(Le n v))by(eapply transitive;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 seen)|apply ArithmeticAdditionCancellation.extend_right]).
 assert(by0:derives G(Le Y v))by(eapply transitive;[exact(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 seen)|apply ArithmeticAdditionCancellation.extend_right]).
 assert(bt:derives G(Le t v))by(eapply transitive;[exact bv|apply ArithmeticDigitBounds.extend_left]).
 assert(cut:derives G(Le(it 128 v)(it 306 v)))by(apply ArithmeticTermTowerBounds.height_monotone;lia).
 pose(ny:=ArithmeticFusedCalleeReadNormal.from_read G Q R v n raw0 e Y mq mr(transitive _ _ _ _ cut sy)(transitive _ _ _ _ cut au)bn by0 seen).
 intros W go;eapply(ArithmeticDevelopedNeutralRows.fixed G R Q R v n Zero Y t W mr mq mr ny nt nl(zero _ _)bn by0 bt sy au).
 intros J f y d more line;apply(go J f y more);pose(seen0:=and_right _ _ _ line).
 exact(ArithmeticFusedCalleeReceipt.pack _ _ _ _ _ _ _ y d(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 1 seen0)
 (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 2 seen0)line).
Qed.
Section Sibling.
Context {G M N Q0 Q P T R H n D z S0 grade parent A V i u L0 K0 raw0 d raw2 e Y}
 (sib:=app(vt i)u)(v:=base n V i u)
 (mm:derives G(conditions M))(mn:derives G(cfg N))(mq0:derives G(conditions Q0))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (mr:derives G(conditions R))(mh:derives G(conditions H))(pt:derives G(inc P T))
 (cash:derives G(space(capacity M N Q)P))(enough:derives G(fund Q R H n(normal_bound Q0)i u))
 (original:derives G(inp M n D z S0 grade parent))(zs:derives G(Eq z(lam A sib)))(nv:derives G(typed N n D V A))
 (seen:derives G(read0 Q0 n raw0 d V))(right:derives G(row Q n Zero V u raw2 e Y))
 (ih:derives G(prior P T parent))(prod0:derives G(Eq A(binary TPi L0 K0)))(terminal:derives G(Not(product L0))).
Let charge:=ArithmeticDevelopedEnclosingSiblingCall.at_bound G Q R H n V(normal_bound Q0)i u(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 seen)enough.
Local Lemma observed_normal:derives G(nf Q n V).
Proof.
 pose(c:=and_left _ _ _ charge);assert(cut:derives G(Le(it 128 v)(it 306 v)))by(apply ArithmeticTermTowerBounds.height_monotone;lia).
 exact(ArithmeticFusedCalleeReadNormal.from_read G Q0 Q v n raw0 d V mq0 mq(transitive _ _ _ _ cut(and_left _ _ _ c))(transitive _ _ _ _ cut(and_right _ _ _ c))
 ltac:(unfold v,base;ArithmeticFusedZeroSelection.pick)ltac:(unfold v,base;ArithmeticFusedZeroSelection.pick)seen).
Qed.

Theorem at_hit J f L t (more:mv G J f)(hit:derives J(raw(rename_parameters f Q)Natural[rn f i;Zero]))
 (literal:derives J(Eq(rn f V)(lam L t))):purchase J(rename_parameters f R)(rn f n)(rn f Y)t.
Proof.
 pose proof(more _ cash)as size0;rewrite ArithmeticFusedExposedCalleeRow.space_ren,capacity_ren in size0.
 pose proof(more _ zs)as first;cbn[rename_formula]in first;unfold sib in first;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in first.
 pose(pt0:=ltac:(lift more pt ArithmeticTypedSourceTransfer.includes_rename):derives J(inc(rename_parameters f P)(rename_parameters f T))).
 pose(second:=at_sibling J(rename_parameters f M)(rename_parameters f N)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f T)
 (rn f n)(rn f D)(rn f z)(rn f S0)(rn f grade)(rn f parent)(rn f A)(rn f V)(rn f i)(rn f u)L t(rn f Y)(rn f raw2)(rn f e)
 ltac:(lift more mm conditions_rename)ltac:(lift more mn ArithmeticTypedSourceTransfer.models_rename)ltac:(lift more mq conditions_rename)
 ltac:(lift more mp conditions_rename)pt0 size0 ltac:(lift more original ArithmeticSourceBinderOffsets.input_ren)first
 ltac:(lift more nv ArithmeticFusedCompactVariableOrigin.typed_ren)hit literal ltac:(lift more right ArithmeticCapturedBinderRows.row_ren)
 ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)).
 pose proof(more _ prod0)as ph;cbn[rename_formula]in ph;rewrite ArithmeticBinaryConstructors.binary_rename in ph.
 pose proof(more _ terminal)as nt0;cbn[Not rename_formula]in nt0;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in nt0.
 pose(no:=at_nonlambda J(rename_parameters f N)(rename_parameters f T)(rn f n)(rn f D)(rn f V)(rn f A)L t(rn f Y)(rn f L0)(rn f K0)
 ltac:(lift more mn ArithmeticTypedSourceTransfer.models_rename)(and_left _ _ _ (and_right _ _ _ pt0))ltac:(lift more nv ArithmeticFusedCompactVariableOrigin.typed_ren)literal second ph nt0).
 pose proof(more _ charge)as pay;rewrite ArithmeticDevelopedEnclosingSiblingCall.funding_ren in pay.
 pose(c:=and_left _ _ _ (and_right _ _ _ pay)).
 exact(at_neutral J(rename_parameters f Q)(rename_parameters f R)(rn f n)(rn f V)L t(rn f raw2)(rn f e)(rn f Y)
 ltac:(lift more mq conditions_rename)ltac:(lift more mr conditions_rename)ltac:(lift more observed_normal ArithmeticHereditaryNormalSyntax.normal_rename)literal
 ltac:(lift more (and_right _ _ _ right) ArithmeticTypedSourcePackets.read_rename)no(and_left _ _ _ c)(and_right _ _ _ c)).
Qed.

(** Both child endpoints can be non-diagonal; the actual diagonal row
    for the variable at the head is constructed from the original typing. *)
Theorem at_purchase:purchase G H n V sib.
Proof.
 assert(nz:derives G(nf M n(lam A sib)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ original))];eqs).
 pose(body:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A sib mm nz).
 pose(fuel:=and_left _ _ _ charge).
 intros W go;eapply(ArithmeticDevelopedEnclosingOperandEndpoint.at_variable G M Q Q n V i u W mm mq mq body observed_normal(and_left _ _ _ fuel)(and_right _ _ _ fuel)).
 intros J f F dh m left;pose proof(m _ charge)as pay;rewrite ArithmeticDevelopedEnclosingSiblingCall.funding_ren in pay.
 pose(Q1:=rename_parameters f Q);pose(R1:=rename_parameters f R);pose(H1:=rename_parameters f H).
 eapply(ArithmeticDevelopedEnclosingApplicationPayment.at_children J Q1 R1 H1(rn f n)(rn f V)(vt(rn f i))(rn f u)F dh F(rn f raw2)(rn f e)(rn f Y)(rename_formula f W)
 ltac:(lift m mq conditions_rename)ltac:(lift m mr conditions_rename)ltac:(lift m mh conditions_rename)(and_right _ _ _ (and_right _ _ _ pay))left
 ltac:(lift m right ArithmeticCapturedBinderRows.row_ren)).
 - intros B g L t Z next literal use.
   pose(both:=join _ _ _ _ _ m next);pose(fg:=fun j=>g(f j)).
   pose proof(next _ left)as left0;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticArgumentPruning.unary_rename in left0;repeat rewrite rename_term_comp in left0.
   pose(h:=ArithmeticDevelopedEnclosingVariablePayment.selected B(rename_parameters fg Q)(rn fg n)(rn fg V)(rn fg i)(rn g F)(rn g dh)L t ltac:(lift both mq conditions_rename)left0 literal).
   eapply(at_hit B fg L t both(and_left _ _ _ h)(and_right _ _ _ h)Z).
   intros E k y ext p;apply(use E k y ext);unfold R1.
   rewrite !ArithmeticCapturedBetaEndpoint.model_comp;repeat rewrite rename_term_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in p;repeat rewrite rename_term_comp in p.
   change (normal_bound(rename_parameters fg R))with(rn fg(normal_bound R))in p;rewrite rename_term_comp in p.
   change (normal_bound(rename_parameters f R))with(rn f(normal_bound R));rewrite rename_term_comp;exact p.
 - intros B g y next bought;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply(go B _ y(join _ _ _ _ _ m next));unfold sib;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
   pose(radius:=ArithmeticDevelopedEnclosingSiblingCall.at_radius _ _ _ _ _ _ _ bought);unfold H1 in radius.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in radius;
   repeat rewrite rename_term_comp in radius;exact radius.
Qed.
End Sibling.
(** The initial sibling, both parent stamps, and both right rows refer to
    this enclosing application. The two smaller grades are its own slots.
    Neither right child is restricted to application-free syntax. *)
Theorem at_site G X K L O Q0 P N Q P2 N2 R H n D fn x z C T r o a0 b0 i0 j0 g0 w h0 endpoint ann c a A i u L0 K0 raw0 d V raw2 e Y
 (M:=obs X)(body:=app(vt c)a)(sib:=app(vt i)u)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq0:derives G(conditions Q0))(mp:derives G(conditions P))
 (mq:derives G(conditions Q))(mp2:derives G(conditions P2))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(pt:derives G(inc P2 N2))
 (cash:derives G(space(budget O Q0)P))(cash2:derives G(space(capacity M N Q)P2))(funded:derives G(fund Q R H n(normal_bound Q0)i u))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (zs:derives G(Eq z(lam A sib)))(prod0:derives G(Eq A(binary TPi L0 K0)))(terminal:derives G(Not(product L0)))
 (hit:derives G(raw Q0 Natural[c;Zero]))(first:derives G(row Q0 n Zero z a raw0 d V))(second:derives G(row Q n Zero V u raw2 e Y))
 (ih:derives G(prior P N(o 9)))(next:derives G(prior P2 N2(o 3))):purchase G H n V sib.
Proof.
 pose(tv:=ArithmeticDevelopedEnclosingOperandEndpoint.at_site G X K L O Q0 P N n D fn x z C T r o a0 b0 i0 j0 g0 w h0 endpoint ann c a A sib V raw0 d
  mm mo mq0 mp ko lo so pn cash inner outer prev head zs hit first ih).
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 eapply(@at_purchase G M N Q0 Q P2 N2 R H n D z(o 0)(o 2)(o 3)A V i u L0 K0 raw0 d raw2 e Y
   mm(and_left _ _ _ (and_right _ _ _ pn))mq0 mq mp2 mr mh pt cash2 funded src zs tv(and_right _ _ _ first)second next prod0 terminal).
Qed.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Lemma ret_ren K L n D x C r a b i j g w h y f:rename_formula f(ret K L n D x C r a b i j g w h y)=
 ret(rename_parameters f K)(rename_parameters f L)(rn f n)(rn f D)(rn f x)(rn f C)(rr f r)(rn f a)(rn f b)(rn f i)(rn f j)(rn f g)(rn f w)(rn f h)(rn f y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Local Lemma observed_size G H k n z t y (paid:derives G(ArithmeticFusedCalleeReceipt.priced H k n z t y)):
 derives G(Le y(normal_bound H)).
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair G H k n z t y _ paid);intros J f raw0 d more _ _ pair.
 exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J(rename_parameters f H)(rn f n)raw0 d(rn f y)3(and_right _ _ _ pair)).
Qed.

Section Registered.
Context {G X K L O Q0 P N Q P2 N2 R H n D fn x z C T r o a0 b0 i0 j0 g0 w h0 endpoint ann c a A i u L0 K0 raw0 d V raw2 e Y}
 (M:=obs X)(body:=app(vt c)a)(sib:=app(vt i)u)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq0:derives G(conditions Q0))(mp:derives G(conditions P))
 (mq:derives G(conditions Q))(mp2:derives G(conditions P2))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(pt:derives G(inc P2 N2))
 (cash:derives G(space(budget O Q0)P))(cash2:derives G(space(capacity M N Q)P2))(funded:derives G(fund Q R H n(normal_bound Q0)i u))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (zs:derives G(Eq z(lam A sib)))(prod0:derives G(Eq A(binary TPi L0 K0)))(terminal:derives G(Not(product L0)))
 (first:derives G(row Q0 n Zero z a raw0 d V))(second:derives G(row Q n Zero V u raw2 e Y))
 (ih:derives G(prior P N(o 9)))(next:derives G(prior P2 N2(o 3))).
Theorem at_booking J f F l (move:mv G J f)(left:derives J(row(rename_parameters f Q0)(rn f n)Zero(rn f z)(vt(rn f c))F l F)):
 ArithmeticDevelopedEnclosingApplicationPayment.booking J(rename_parameters f H)(rn f n)(rn f V)F.
Proof.
 intros B g A1 t W more literal go.
 pose(both:=join _ _ _ _ _ move more);pose(fg:=fun j=>g(f j)).
 pose proof(more _ left)as left0;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticArgumentPruning.unary_rename in left0;repeat rewrite rename_term_comp in left0.
 pose(hit:=ArithmeticDevelopedEnclosingVariablePayment.selected B(rename_parameters fg Q0)(rn fg n)(rn fg z)(rn fg c)(rn g F)(rn g l)A1 t ltac:(lift both mq0 conditions_rename)left0 literal).
 pose proof(both _ zs)as real;unfold sib in real;cbn[rename_formula]in real;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in real.
 pose(eq:=transitivity _ _ _ _ (symmetry _ _ _ real)(and_right _ _ _ hit)).
 pose proof(both _ cash)as cost0;rewrite ArithmeticFusedExposedCalleeRow.space_ren,ArithmeticDevelopedEnclosingOperandTyping.budget_ren in cost0.
 pose proof(both _ cash2)as cost2;rewrite ArithmeticFusedExposedCalleeRow.space_ren,capacity_ren in cost2.
 pose proof(both _ outer)as out;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in out.
 pose proof(both _ head)as hd;unfold body in hd;cbn[rename_formula]in hd;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in hd.
 pose proof(both _ prod0)as pr;cbn[rename_formula]in pr;rewrite ArithmeticBinaryConstructors.binary_rename in pr.
 pose proof(both _ terminal)as no;cbn[Not rename_formula]in no;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in no.
 pose(paid:=at_site B(ArithmeticSelectedStampWitness.ren fg X)(rename_parameters fg K)(rename_parameters fg L)(rename_parameters fg O)(rename_parameters fg Q0)
 (rename_parameters fg P)(rename_parameters fg N)(rename_parameters fg Q)(rename_parameters fg P2)(rename_parameters fg N2)(rename_parameters fg R)(rename_parameters fg H)
 (rn fg n)(rn fg D)(rn fg fn)(rn fg x)(rn fg z)(rn fg C)(rn fg T)(rr fg r)(rr fg o)(rn fg a0)(rn fg b0)(rn fg i0)(rn fg j0)(rn fg g0)(rn fg w)(rn fg h0)(rn fg endpoint)
 (rn fg ann)(rn fg c)(rn fg a)(rn fg A)(rn fg i)(rn fg u)(rn fg L0)(rn fg K0)(rn fg raw0)(rn fg d)(rn fg V)(rn fg raw2)(rn fg e)(rn fg Y)
 ltac:(lift both mm conditions_rename)ltac:(lift both mo conditions_rename)ltac:(lift both mq0 conditions_rename)ltac:(lift both mp conditions_rename)
 ltac:(lift both mq conditions_rename)ltac:(lift both mp2 conditions_rename)ltac:(lift both mr conditions_rename)ltac:(lift both mh conditions_rename)
 ltac:(lift both ko ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both lo ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both so ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift both pn ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both pt ArithmeticTypedSourceTransfer.includes_rename)cost0 cost2
 ltac:(lift both funded ArithmeticDevelopedEnclosingSiblingCall.funding_ren)ltac:(lift both inner ArithmeticOriginalApplicationOccurrences.origin_ren)out ltac:(lift both prev ret_ren)
 hd real pr no(and_left _ _ _ hit)ltac:(lift both first ArithmeticCapturedBinderRows.row_ren)ltac:(lift both second ArithmeticCapturedBinderRows.row_ren)
 ltac:(lift both ih ArithmeticFusedReturnGradeInduction.prior_ren)ltac:(lift both next ArithmeticFusedReturnGradeInduction.prior_ren)).
 eapply(ArithmeticDevelopedEnclosingSiblingCall.at_equal _ _ _ _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq)paid W).
 intros E k y ext obj;apply(go E k y ext).
 rewrite !ArithmeticCapturedBetaEndpoint.model_comp;repeat rewrite rename_term_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in obj;repeat rewrite rename_term_comp in obj.
 change (normal_bound(rename_parameters fg H))with(rn fg(normal_bound H))in obj;rewrite rename_term_comp in obj.
 change (normal_bound(rename_parameters f H))with(rn f(normal_bound H));rewrite rename_term_comp;exact obj.
Qed.
(** Return the first enclosing application against its own registered parent.
    Each supplied right-child row keeps its own raw and endpoint. *)
Theorem at_parent U S Z (v:=ArithmeticDevelopedEnclosingApplicationPayment.cap Q0(normal_bound H))
 (mu:derives G(conditions U))(uo:derives G(inc U O))(cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price U O))
 (room:derives G(ArithmeticDevelopedEnclosingApplicationPayment.price U v))(parent_ih:derives G(prior O S(o 9)))
 (sy:derives G(Le(it 306(base n z c a))(syntax_bound Q0)))(au:derives G(Le(it 306(base n z c a))(normal_bound Q0)))
 (go:forall J f y raw1 dh,mv G J f->derives J(ArithmeticFusedCalleeReceipt.priced(rename_parameters f U)(it 2202(rn f v))(rn f n)(rn f z)(rn f body)y)->
 derives J(ret(rename_parameters f O)(rename_parameters f S)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
  (rn f ann)(rn f body)(rn f(o 3))(rn f(o 5))(rn f(o 9))raw1 dh y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w h0 endpoint ann body
  mm mo ko lo so inner outer prev head).
 pose(sub:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ binder)))).
 pose(original:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 eapply(ArithmeticDevelopedEnclosingOperandEndpoint.at_variable G O M Q0 n z c a Z mo mm mq0 (and_right _ _ _ sub)(and_right _ _ _ (and_left _ _ _ original))sy au).
 intros J f F dh m left.
 pose proof(m _ outer)as out;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in out.
 pose proof(m _ head)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h.
 pose proof(m _ room)as room1;unfold ArithmeticDevelopedEnclosingApplicationPayment.price in room1;rewrite ArithmeticDevelopedEnclosingReplay.price_ren in room1;unfold v in room1;rewrite ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in room1.
 eapply(ArithmeticDevelopedEnclosingApplicationPayment.at_parent J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f K)(rename_parameters f L)(rename_parameters f O)
 (rename_parameters f S)(rename_parameters f Q0)(rename_parameters f H)(rename_parameters f U)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f z)(rn f C)(rn f T)
 (rr f r)(rr f o)(rn f a0)(rn f b0)(rn f i0)(rn f j0)(rn f g0)(rn f w)(rn f h0)(rn f endpoint)(rn f ann)(rn f body)(vt(rn f c))(rn f a)F dh F(rn f raw0)(rn f d)(rn f V)(rename_formula f Z)
 ltac:(lift m mm conditions_rename)ltac:(lift m mo conditions_rename)ltac:(lift m mq0 conditions_rename)ltac:(lift m mh conditions_rename)ltac:(lift m mu conditions_rename)
 ltac:(lift m ko ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m lo ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m so ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift m uo ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m cost ArithmeticFusedSymbolicLambdaReturn.price_ren)room1
 ltac:(lift m inner ArithmeticOriginalApplicationOccurrences.origin_ren)out ltac:(lift m prev ret_ren)h ltac:(unfold body;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;apply eq_reflexivity)left
 ltac:(lift m first ArithmeticCapturedBinderRows.row_ren)(at_booking J f F dh m left)ltac:(lift m parent_ih ArithmeticFusedReturnGradeInduction.prior_ren)).
 - intros B g y raw1 k more paid returned;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
   eapply(go B _ y raw1 k both).
   + rewrite ArithmeticCapturedBetaEndpoint.model_comp in paid;repeat rewrite rename_term_comp in paid.
     unfold v;change (normal_bound(rename_parameters f H))with(rn f(normal_bound H))in paid;rewrite <-(ArithmeticDevelopedEnclosingApplicationPayment.cap_ren Q0(normal_bound H)f)in paid;rewrite rename_term_comp in paid;exact paid.
   + rewrite !ArithmeticCapturedBetaEndpoint.model_comp in returned;unfold ret,ArithmeticSuperdevelopmentSubstitutionInduction.ren in returned|-*;repeat rewrite rename_term_comp in returned;exact returned.
Qed.
(** Replay the stored enclosing frame, with its original marked sibling,
    after paying the possibly reducing body argument in the separate checker. *)
Theorem at_kept U S F U1 q s child mark phys mark1 whole mark2 l Z
 (v:=ArithmeticDevelopedEnclosingApplicationPayment.cap Q0(normal_bound H))
 (total:=ArithmeticDevelopedEnclosingReplay.budget n whole ann body z l(o 8)(normal_bound U)(normal_bound U))
 (mu:derives G(conditions U))(uo:derives G(inc U O))(cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price U O))
 (room:derives G(ArithmeticDevelopedEnclosingApplicationPayment.price U v))(parent_ih:derives G(prior O S(o 9)))
 (sy:derives G(Le(it 306(base n z c a))(syntax_bound Q0)))(au:derives G(Le(it 306(base n z c a))(normal_bound Q0)))
 (mf:derives G(conditions F))(mu1:derives G(conditions U1))(frame_room:derives G(ArithmeticDevelopedEnclosingContinuation.price U1 total))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (frame:ArithmeticDevelopedSignedEnclosingReturn.placement G q(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead)s n child mark z(o 12)phys mark1 whole mark2)
 (left:derives G(ArithmeticFusedFixedStandardRead.receipt F l n phys endpoint))
 (go:forall J f y raw1 dh,mv G J f->derives J(ArithmeticFusedFixedStandardRead.receipt(rename_parameters f U1)(it 2202(rn f total))(rn f n)(rn f whole)y)->
 derives J(ret(rename_parameters f O)(rename_parameters f S)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
  (rn f ann)(rn f body)(rn f(o 3))(rn f(o 5))(rn f(o 9))raw1 dh y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(sibling:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D(app fn x)z T o(s 8)(s 10)mm outer valid
  (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
 pose(fe:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 pose(pe:=ArithmeticDevelopedSignedEnclosingReturn.parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(stored:derives G(Eq(app phys(s 8))whole))by(eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact fe|apply eq_reflexivity]|exact pe]).
 eapply(at_parent U S Z mu uo cost room parent_ih sy au).
 intros J f y raw1 dh more sub settled;apply(go J f y raw1 dh more);[|exact settled].
 pose proof(more _ head)as eh;cbn[rename_formula]in eh;rewrite ArithmeticBinaryConstructors.binary_rename in eh.
 pose proof(more _ stored)as ew;cbn[rename_formula]in ew;rewrite ArithmeticBinaryConstructors.binary_rename in ew.
 unfold total;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren.
 eapply(ArithmeticDevelopedEnclosingContinuation.at_booked J(rename_parameters f F)(rename_parameters f M)(rename_parameters f U)(rename_parameters f U1)
  (rn f n)(rn f phys)(rn f(s 8))(rn f whole)(rn f endpoint)(rn f ann)(rn f body)(rn f z)(rn f l)(rn f(o 8))(it 2202(rn f v))y(normal_bound(rename_parameters f U))
  ltac:(lift more mf conditions_rename)ltac:(lift more mm conditions_rename)ltac:(lift more mu conditions_rename)ltac:(lift more mu1 conditions_rename)).
 - pose proof(more _ frame_room)as pay;rewrite ArithmeticDevelopedEnclosingContinuation.price_ren in pay;unfold total in pay;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren in pay;exact pay.
 - lift more left ArithmeticFusedFixedStandardRead.receipt_ren.
 - exact eh.
 - lift more sibling ArithmeticTypedSourcePackets.read_rename.
 - exact ew.
 - exact sub.
 - pose proof(more _ (and_right _ _ _ room))as lim;cbn[rename_formula]in lim;rewrite ArithmeticTermTowerBounds.iterate_rename in lim;exact lim.
 - eapply observed_size;exact sub.
Qed.
End Registered.
End ArithmeticDevelopedEnclosingSiblingEndpoint.
Print Assumptions ArithmeticDevelopedEnclosingSiblingEndpoint.at_sibling.
Print Assumptions ArithmeticDevelopedEnclosingSiblingEndpoint.at_nonlambda.
Print Assumptions ArithmeticDevelopedEnclosingSiblingEndpoint.at_neutral.
Print Assumptions ArithmeticDevelopedEnclosingSiblingEndpoint.at_hit.
Print Assumptions ArithmeticDevelopedEnclosingSiblingEndpoint.at_purchase.
Print Assumptions ArithmeticDevelopedEnclosingSiblingEndpoint.at_site.
Print Assumptions ArithmeticDevelopedEnclosingSiblingEndpoint.at_booking.
Print Assumptions ArithmeticDevelopedEnclosingSiblingEndpoint.at_parent.
Print Assumptions ArithmeticDevelopedEnclosingSiblingEndpoint.at_kept.
