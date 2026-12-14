(** Expose a reusable strict domain step at an actual enclosing lambda.
    Each computed argument inherits its domain's original sort code and
    value. A further variable call can use the same return prefix at its
    strictly smaller grade in the designated pair of checkers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticNormalizedProgram ArithmeticFusedCompactVariableOrigin ArithmeticFusedExposedCalleeRow ArithmeticFusedReturnGradeInduction
 ArithmeticDevelopedEnclosingContinuation ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedSignedEnclosingReturn ArithmeticFusedFixedStandardRead ArithmeticLiftedPassAgreementEffects ArithmeticWorkerBodyParallelProgram
 ArithmeticDevelopedEnclosingSiblingEndpoint ArithmeticPrefixRules ArithmeticCapturedBetaEndpoint ArithmeticFusedSymbolicLambdaReturn
 ArithmeticDevelopedEnclosingOperandEndpoint ArithmeticDevelopedEnclosingSecondOperand ArithmeticDevelopedNeutralRows ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticDevelopedEnclosingOperandTyping ArithmeticDevelopedEnclosingNestedBinder ArithmeticDevelopedEnclosingVariablePayment ArithmeticDevelopedParentCallee
 ArithmeticDevelopedEnclosingSiblingCall ArithmeticFusedCalleeReadNormal ArithmeticTypedSourcePackets ArithmeticFusedCalleeReceipt ArithmeticDevelopedEnclosingApplicationPayment ArithmeticSourceSubstitutionReadbackPrice ArithmeticTermTowerBounds ArithmeticFusedRetainedCalleeFormation ArithmeticRankedLookupInterfaces ArithmeticFusedZeroHead ArithmeticFusedZeroSelection
 ArithmeticSourceBinderOffsets ArithmeticCapturedBinderRows ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEnclosingPayment
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCapturedLowerEntry ArithmeticBinderSkeletonCertified.
Module ArithmeticDevelopedEnclosingDomainStep.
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

Definition next G M n D T parent A body y Z:=forall J f B ca ia cb ib,mv G J f->
 derives J(Eq(rn f T)(binary TPi(rn f A)B))->derives J(And(Le(Succ ia)(rn f parent))(Le ib(rn f parent)))->
 derives J(Le(Succ(rn f A))(rn f T))->derives J(form(rename_parameters f M)(rn f n)(rn f D)(rn f A)(rn f body)B ca ia cb ib)->
 derives J(inp(rename_parameters f M)(rn f n)(rn f D)(rn f y)(rn f A)ca ia)->derives J(rename_formula f Z).

Theorem at_input G M n D z T code parent A body y Z
 (mm:derives G(conditions M))(src:derives G(inp M n D z T code parent))(head:derives G(Eq z(lam A body)))
 (value:derives G(typed M n D y A))(go:next G M n D T parent A body y Z):derives G Z.
Proof.
 assert(nz:derives G(nf M n(lam A body)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ src))];eqs).
 pose(na:=ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.LamNode n A body mm nz).
 eapply(ArithmeticDevelopedParentCallee.declaration G M n D z T code parent A body Z mm src head).
 intros J f B ca ia cb ib more prod0 price parts.
 assert(smaller:derives J(Le(Succ(rn f A))(rn f T)))by(eapply right_equality;[apply symmetry;exact prod0|apply ArithmeticBinaryConstructors.first_bound]).
 apply(go J f B ca ia cb ib more prod0 price smaller parts).
 pose(dom:=and_left _ _ _ (and_left _ _ _ parts)).
 apply and_intro;[lift more value ArithmeticFusedCompactVariableOrigin.typed_ren|].
 apply and_intro;[apply and_intro;[exact(and_left _ _ _ dom)|lift more na ArithmeticHereditaryNormalSyntax.normal_rename]|exact(and_right _ _ _ dom)].
Qed.

(** A single funded step. The sort of the application domain and the
    original typing of the variable call come from the same lambda. *)
Theorem at_transition G M Q P N n D V A ca ia L j u Y E t raw3 e3 W
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pn:derives G(inc P N))
 (cash:derives G(space(budget M Q)P))(src:derives G(inp M n D V A ca ia))(vs:derives G(Eq V(lam L(app(vt j)u))))
 (ty:derives G(typed M n D Y L))(ys:derives G(Eq Y(lam E t)))(hit:derives G(raw Q Natural[j;Zero]))
 (kid:derives G(row Q n Zero Y u raw3 e3 W))(ih:derives G(prior P N ia)):derives G(typed N n D W E).
Proof.
 eapply(at_input G M n D V A ca ia L(app(vt j)u)Y _ mm src vs ty).
 intros J f C da di db dj more _ strict _ parts sy;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose(tb:=and_right _ _ _ parts);rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in tb.
 pose proof(more _ cash)as cost;rewrite ArithmeticFusedExposedCalleeRow.space_ren,ArithmeticDevelopedEnclosingOperandTyping.budget_ren in cost.
 pose proof(more _ ys)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 exact(ArithmeticDevelopedEnclosingOperandEndpoint.at_body J(rename_parameters f M)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f N)(rn f ia)
 (rn f n)(rn f D)(rn f L)(rn f Y)(rn f j)(rn f u)C da di(rn f E)(rn f t)(rn f W)(rn f raw3)(rn f e3)
 ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)ltac:(lift more mp conditions_rename)ltac:(lift more pn ArithmeticTypedSourceTransfer.includes_rename)
 cost sy(and_left _ _ _ tb)(and_right _ _ _ tb)sh ltac:(lift more hit fact_rename)ltac:(lift more kid ArithmeticCapturedBinderRows.row_ren)
 ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)(and_left _ _ _ strict)).
Qed.

Theorem at_next G M Q P N n D z S0 code parent A b V L j u Y E t raw3 e3 W
 (mm:derives G(conditions M))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pn:derives G(inc P N))
 (cash:derives G(space(budget M Q)P))(src:derives G(inp M n D z S0 code parent))(zs:derives G(Eq z(lam A b)))(tv:derives G(typed M n D V A))
 (vs:derives G(Eq V(lam L(app(vt j)u))))(ty:derives G(typed M n D Y L))(ys:derives G(Eq Y(lam E t)))
 (hit:derives G(raw Q Natural[j;Zero]))(kid:derives G(row Q n Zero Y u raw3 e3 W))(ih:derives G(prior P N parent)):derives G(typed N n D W E).
Proof.
 eapply(at_input G M n D z S0 code parent A b V _ mm src zs tv).
 intros J f B ca ia cb ib more _ strict _ _ sv;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose proof(more _ cash)as cost;rewrite ArithmeticFusedExposedCalleeRow.space_ren,ArithmeticDevelopedEnclosingOperandTyping.budget_ren in cost.
 pose proof(more _ vs)as vh;cbn[rename_formula]in vh;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in vh.
 pose proof(more _ ys)as yh;cbn[rename_formula]in yh;rewrite ArithmeticBinaryConstructors.binary_rename in yh.
 pose proof(more _ ih)as pref;rewrite ArithmeticFusedReturnGradeInduction.prior_ren in pref.
 exact(at_transition J(rename_parameters f M)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f V)(rn f A)ca ia(rn f L)(rn f j)(rn f u)(rn f Y)(rn f E)(rn f t)(rn f raw3)(rn f e3)(rn f W)
 ltac:(lift more mm conditions_rename)ltac:(lift more mq conditions_rename)ltac:(lift more mp conditions_rename)ltac:(lift more pn ArithmeticTypedSourceTransfer.includes_rename)
 cost sv vh ltac:(lift more ty ArithmeticFusedCompactVariableOrigin.typed_ren)yh ltac:(lift more hit fact_rename)ltac:(lift more kid ArithmeticCapturedBinderRows.row_ren)
 (ArithmeticPrefixRules.restrict _ _ _ _ pref(ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ strict)))).
Qed.
Definition radius M N T:=sum[syntax_bound M;normal_bound M;syntax_bound N;normal_bound N;syntax_bound T;normal_bound T].
Definition payment M N T Q:=budget(inst(radius M N T)Zero Zero Zero Zero)Q.
Lemma payment_ren M N T Q f:rn f(payment M N T Q)=payment(rename_parameters f M)(rename_parameters f N)(rename_parameters f T)(rename_parameters f Q).
Proof. unfold payment;rewrite ArithmeticDevelopedEnclosingOperandTyping.budget_ren,ArithmeticTypedModelSyntax.instance_rename;reflexivity. Qed.

(** Join the three actual source/endpoint observers before exposing the
    domains. The third lower row still uses its own designated payer. *)
Theorem at_models G M N T Q P U n D z S0 code parent A b V L j a Y E t raw3 e3 W (v:=radius M N T)
 (mm:derives G(conditions M))(mn:derives G(cfg N))(mt:derives G(cfg T))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pu:derives G(inc P U))
 (cash:derives G(space(payment M N T Q)P))(src:derives G(inp M n D z S0 code parent))(zs:derives G(Eq z(lam A b)))(tv:derives G(typed N n D V A))
 (vs:derives G(Eq V(lam L(app(vt j)a))))(ty:derives G(typed T n D Y L))(ys:derives G(Eq Y(lam E t)))
 (hit:derives G(raw Q Natural[j;Zero]))(kid:derives G(row Q n Zero Y a raw3 e3 W))(ih:derives G(prior P U parent)):derives G(typed U n D W E).
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G v);intros J f R W0 W1 W2 m _ _ _ _ mh;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose(H:=inst(rn f v)R W0 W1 W2).
 assert(include0:forall C,derives G(cfg C)->derives G(Le(syntax_bound C)v)->derives G(Le(normal_bound C)v)->derives J(inc(rename_parameters f C)H)).
 {intros C mc bs bn;apply and_intro;[lift m mc ArithmeticTypedSourceTransfer.models_rename|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mh)|apply and_intro]];
  eapply transitive;[exact(m _ bs)|apply ArithmeticTypedModelSyntax.syntax_cover|exact(m _ bn)|apply ArithmeticTypedModelSyntax.normal_cover]. }
 pose(sM:=include0 M(ArithmeticTypedSourceTransfer.joint _ _ mm)ltac:(unfold v,radius;ArithmeticFusedZeroSelection.pick)ltac:(unfold v,radius;ArithmeticFusedZeroSelection.pick)).
 pose(sN:=include0 N mn ltac:(unfold v,radius;ArithmeticFusedZeroSelection.pick)ltac:(unfold v,radius;ArithmeticFusedZeroSelection.pick)).
 pose(sT:=include0 T mt ltac:(unfold v,radius;ArithmeticFusedZeroSelection.pick)ltac:(unfold v,radius;ArithmeticFusedZeroSelection.pick)).
 pose(s0:=ArithmeticDevelopedSignedEnclosingReturn.input_up J(rename_parameters f M)H(rn f n)(rn f D)(rn f z)(rn f S0)(rn f code)(rn f parent)sM ltac:(lift m src ArithmeticSourceBinderOffsets.input_ren)).
 pose(v0:=typed_up J(rename_parameters f N)H(rn f n)(rn f D)(rn f V)(rn f A)sN ltac:(lift m tv ArithmeticFusedCompactVariableOrigin.typed_ren)).
 pose(y0:=typed_up J(rename_parameters f T)H(rn f n)(rn f D)(rn f Y)(rn f L)sT ltac:(lift m ty ArithmeticFusedCompactVariableOrigin.typed_ren)).
 pose proof(m _ zs)as zh;cbn[rename_formula]in zh;rewrite ArithmeticBinaryConstructors.binary_rename in zh.
 pose proof(m _ vs)as vh;cbn[rename_formula]in vh;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in vh.
 pose proof(m _ ys)as yh;cbn[rename_formula]in yh;rewrite ArithmeticBinaryConstructors.binary_rename in yh.
 pose proof(m _ cash)as bill;rewrite ArithmeticFusedExposedCalleeRow.space_ren,payment_ren in bill.
 exact(at_next J H(rename_parameters f Q)(rename_parameters f P)(rename_parameters f U)(rn f n)(rn f D)(rn f z)(rn f S0)(rn f code)(rn f parent)
 (rn f A)(rn f b)(rn f V)(rn f L)(rn f j)(rn f a)(rn f Y)(rn f E)(rn f t)(rn f raw3)(rn f e3)(rn f W)
 mh ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)ltac:(lift m pu ArithmeticTypedSourceTransfer.includes_rename)bill s0 zh v0 vh y0 yh
 ltac:(lift m hit fact_rename)ltac:(lift m kid ArithmeticCapturedBinderRows.row_ren)ltac:(lift m ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.

(** Three successive actual right-child rows identify the third endpoint's
    type at the innermost literal binder, including positive product domains. *)
Theorem at_site G X K L O Q P N Q2 P2 N2 Q3 P3 N3 n D fn x z C T r o a0 b0 i0 j0 g0 w h0 endpoint ann c a A i u L1 j a3 E t raw0 d V raw2 e Y raw3 e3 W
 (M:=obs X)(body:=app(vt c)a)(sib:=app(vt i)u)(next_body:=app(vt j)a3)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (mq2:derives G(conditions Q2))(mp2:derives G(conditions P2))(mq3:derives G(conditions Q3))(mp3:derives G(conditions P3))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(pn2:derives G(inc P2 N2))(pn3:derives G(inc P3 N3))
 (cash:derives G(space(budget O Q)P))(cash2:derives G(space(capacity M N Q2)P2))(cash3:derives G(space(payment M N N2 Q3)P3))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (zs:derives G(Eq z(lam A sib)))(vs:derives G(Eq V(lam L1 next_body)))(ys:derives G(Eq Y(lam E t)))
 (hit:derives G(raw Q Natural[c;Zero]))(first:derives G(row Q n Zero z a raw0 d V))
 (hit2:derives G(raw Q2 Natural[i;Zero]))(second:derives G(row Q2 n Zero V u raw2 e Y))
 (hit3:derives G(raw Q3 Natural[j;Zero]))(third:derives G(row Q3 n Zero Y a3 raw3 e3 W))
 (ih:derives G(prior P N(o 9)))(ih2:derives G(prior P2 N2(o 3)))(ih3:derives G(prior P3 N3(o 3))):derives G(typed N3 n D W E).
Proof.
 pose(tv:=ArithmeticDevelopedEnclosingOperandEndpoint.at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w h0 endpoint ann c a A sib V raw0 d
 mm mo mq mp ko lo so pn cash inner outer prev head zs hit first ih).
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(mn:=and_left _ _ _ (and_right _ _ _ pn));pose(mt:=and_left _ _ _ (and_right _ _ _ pn2)).
 pose(ty:=ArithmeticDevelopedEnclosingSiblingEndpoint.at_sibling G M N Q2 P2 N2 n D z(o 0)(o 2)(o 3)A V i u L1 next_body Y raw2 e
 mm mn mq2 mp2 pn2 cash2 src zs tv hit2 vs second ih2).
 exact(at_models G M N N2 Q3 P3 N3 n D z(o 0)(o 2)(o 3)A sib V L1 j a3 Y E t raw3 e3 W mm mn mt mq3 mp3 pn3 cash3
 src zs tv vs ty ys hit3 third ih3).
Qed.
End ArithmeticDevelopedEnclosingDomainStep.
Print Assumptions ArithmeticDevelopedEnclosingDomainStep.at_input.
Print Assumptions ArithmeticDevelopedEnclosingDomainStep.at_transition.
Print Assumptions ArithmeticDevelopedEnclosingDomainStep.at_next.
Print Assumptions ArithmeticDevelopedEnclosingDomainStep.at_models.
Print Assumptions ArithmeticDevelopedEnclosingDomainStep.at_site.
