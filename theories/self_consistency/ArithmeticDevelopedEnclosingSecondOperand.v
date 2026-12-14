(** Type the next computed argument when the selected sibling's own body is
    a variable-headed application. The sibling declaration supplies the strict
    domain predecessor at its ORIGINAL classifier grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticNormalizedProgram ArithmeticFusedCompactVariableOrigin ArithmeticFusedExposedCalleeRow ArithmeticFusedReturnGradeInduction
 ArithmeticDevelopedEnclosingOperandTyping ArithmeticDevelopedEnclosingNestedBinder ArithmeticDevelopedEnclosingVariablePayment ArithmeticDevelopedParentCallee
 ArithmeticDevelopedEnclosingSiblingCall ArithmeticFusedCalleeReadNormal ArithmeticTypedSourcePackets ArithmeticFusedCalleeReceipt ArithmeticDevelopedEnclosingApplicationPayment ArithmeticSourceSubstitutionReadbackPrice ArithmeticTermTowerBounds ArithmeticFusedRetainedCalleeFormation ArithmeticRankedLookupInterfaces ArithmeticFusedZeroHead ArithmeticFusedZeroSelection
 ArithmeticSourceBinderOffsets ArithmeticCapturedBinderRows ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEnclosingPayment
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCapturedLowerEntry ArithmeticBinderSkeletonCertified.
Module ArithmeticDevelopedEnclosingSecondOperand.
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
Definition size M N:=sum[syntax_bound M;normal_bound M;syntax_bound N;normal_bound N].
Definition capacity M N Q:=budget(inst(size M N)Zero Zero Zero Zero)Q.
Lemma capacity_ren M N Q f:rn f(capacity M N Q)=capacity(rename_parameters f M)(rename_parameters f N)(rename_parameters f Q).
Proof. unfold capacity;rewrite ArithmeticDevelopedEnclosingOperandTyping.budget_ren,ArithmeticTypedModelSyntax.instance_rename;reflexivity. Qed.
Local Lemma typed_up G M H n D a T (mh:derives G(inc M H))(src:derives G(typed M n D a T)):derives G(typed H n D a T).
Proof. apply and_intro;[eapply(ArithmeticTypedSourceTransfer.auxiliary G M H ArithmeticNormalizedProgram.Typing _ mh);exact(and_left _ _ _ src)|
 eapply(ArithmeticTypedSourceTransfer.auxiliary G M H ArithmeticNormalizedProgram.Normal _ mh);exact(and_right _ _ _ src)]. Qed.

Theorem at_fields G M N Q P T n D A V i u B ca ia cb ib parent L t Y e (w:=size M N)
 (mm:derives G(conditions M))(mn:derives G(cfg N))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pt:derives G(inc P T))
 (cash:derives G(space(capacity M N Q)P))(nv:derives G(typed N n D V A))(na:derives G(nf M n A))
 (body:derives G(form M n D A(app(vt i)u)B ca ia cb ib))(hit:derives G(raw Q Natural[i;Zero]))(shape:derives G(Eq V(lam L t)))
 (kid:derives G(row Q n Zero V u Y e Y))(ih:derives G(prior P T parent))(strict:derives G(Le(Succ ia)parent)):derives G(typed T n D Y L).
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
 eapply(ArithmeticDevelopedEnclosingOperandTyping.at_body J H(rename_parameters f Q)(rename_parameters f P)(rename_parameters f T)(rn f parent)
 (rn f n)(rn f D)(rn f A)(rn f V)(rn f i)(rn f u)(rn f B)(rn f ca)(rn f ia)(rn f L)(rn f t)(rn f Y)(rn f e)
 mh ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)ltac:(lift m pt ArithmeticTypedSourceTransfer.includes_rename)enough src
 (and_left _ _ _ tr)(and_right _ _ _ tr)
 ltac:(pose proof(m _ shape)as z;cbn[rename_formula]in z;rewrite ArithmeticBinaryConstructors.binary_rename in z;exact z)
 ltac:(lift m hit fact_rename)ltac:(lift m kid ArithmeticCapturedBinderRows.row_ren)ltac:(lift m ih ArithmeticFusedReturnGradeInduction.prior_ren)(m _ strict)).
Qed.
Theorem at_sibling G M N Q P T n D z S0 grade parent A V i u L t Y e (b:=app(vt i)u)
 (mm:derives G(conditions M))(mn:derives G(cfg N))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pt:derives G(inc P T))
 (cash:derives G(space(capacity M N Q)P))(original:derives G(inp M n D z S0 grade parent))(zs:derives G(Eq z(lam A b)))
 (nv:derives G(typed N n D V A))(hit:derives G(raw Q Natural[i;Zero]))(shape:derives G(Eq V(lam L t)))
 (kid:derives G(row Q n Zero V u Y e Y))(ih:derives G(prior P T parent)):derives G(typed T n D Y L).
Proof.
 assert(nz:derives G(nf M n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ original))];eqs).
 pose(na:=ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.LamNode n A b mm nz).
 eapply(ArithmeticDevelopedParentCallee.declaration G M n D z S0 grade parent A b _ mm original zs).
 intros J f B ca ia cb ib m _ grade0 body;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 unfold b in body;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in body.
 pose proof(m _ cash)as enough;rewrite ArithmeticFusedExposedCalleeRow.space_ren,capacity_ren in enough.
 exact(at_fields J(rename_parameters f M)(rename_parameters f N)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f T)
 (rn f n)(rn f D)(rn f A)(rn f V)(rn f i)(rn f u)B ca ia cb ib(rn f parent)(rn f L)(rn f t)(rn f Y)(rn f e)
 ltac:(lift m mm conditions_rename)ltac:(lift m mn ArithmeticTypedSourceTransfer.models_rename)ltac:(lift m mq conditions_rename)
 ltac:(lift m mp conditions_rename)ltac:(lift m pt ArithmeticTypedSourceTransfer.includes_rename)enough
 ltac:(lift m nv ArithmeticFusedCompactVariableOrigin.typed_ren)ltac:(lift m na ArithmeticHereditaryNormalSyntax.normal_rename)body
 ltac:(lift m hit fact_rename)ltac:(pose proof(m _ shape)as z0;cbn[rename_formula]in z0;rewrite ArithmeticBinaryConstructors.binary_rename in z0;exact z0)
 ltac:(lift m kid ArithmeticCapturedBinderRows.row_ren)ltac:(lift m ih ArithmeticFusedReturnGradeInduction.prior_ren)(and_left _ _ _ grade0)).
Qed.

(** The two memberships refer to consecutive actual variable calls. The
    second induction is at the grade of the first registered argument's type. *)
Theorem at_site G X K L O Q P N Q2 P2 N2 n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A i u V e L1 t Y d
 (M:=obs X)(body:=app(vt c)a)(sib:=app(vt i)u)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (mq2:derives G(conditions Q2))(mp2:derives G(conditions P2))(ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))
 (pn:derives G(inc P N))(pn2:derives G(inc P2 N2))(cash:derives G(space(budget O Q)P))(cash2:derives G(space(capacity M N Q2)P2))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (zs:derives G(Eq z(lam A sib)))(num:derives G(raw Q Natural[c;Zero]))(first:derives G(row Q n Zero z a V e V))
 (vs:derives G(Eq V(lam L1 t)))(num2:derives G(raw Q2 Natural[i;Zero]))(second:derives G(row Q2 n Zero V u Y d Y))
 (ih:derives G(prior P N(o 9)))(next:derives G(prior P2 N2(o 3))):derives G(typed N2 n D Y L1).
Proof.
 pose(first0:=ArithmeticDevelopedEnclosingOperandTyping.at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A sib V e
 mm mo mq mp ko lo so pn cash inner outer prev head zs num first ih).
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 exact(at_sibling G M N Q2 P2 N2 n D z(o 0)(o 2)(o 3)A V i u L1 t Y d mm(and_left _ _ _ (and_right _ _ _ pn))mq2 mp2 pn2 cash2 src zs first0 num2 vs second next).
Qed.

Theorem at_request G M N Q P T F R n D z S0 grade parent A V i u (b:=app(vt i)u)
 (mm:derives G(conditions M))(mn:derives G(cfg N))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pt:derives G(inc P T))
 (cash:derives G(space(capacity M N Q)P))(original:derives G(inp M n D z S0 grade parent))(zs:derives G(Eq z(lam A b)))
 (nv:derives G(typed N n D V A))(ih:derives G(prior P T parent))
 (pay:forall J f Y e L t,mv G J f->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f V)(rn f u)Y e Y)->
 derives J(raw(rename_parameters f Q)Natural[rn f i;Zero])->derives J(Eq(rn f V)(lam L t))->derives J(lambda Y)->
 derives J(Not(pure(rn f(normal_bound F))t))->derives J(typed(rename_parameters f T)(rn f n)(rn f D)Y L)->derives J(product L)->
 purchase J(rename_parameters f R)(rn f n)Y t):ArithmeticDevelopedEnclosingVariablePayment.demand G F Q R n V i u.
Proof.
 intros J f Y e L t more kid hit head high miss.
 pose proof(more _ cash)as fund;rewrite ArithmeticFusedExposedCalleeRow.space_ren,capacity_ren in fund.
 pose proof(more _ zs)as lit;cbn[rename_formula]in lit;unfold b in lit;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in lit.
 pose(pt1:=ltac:(lift more pt ArithmeticTypedSourceTransfer.includes_rename):derives J(inc(rename_parameters f P)(rename_parameters f T))).
 pose(ty0:=at_sibling J(rename_parameters f M)(rename_parameters f N)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f T)
 (rn f n)(rn f D)(rn f z)(rn f S0)(rn f grade)(rn f parent)(rn f A)(rn f V)(rn f i)(rn f u)L t Y e
 ltac:(lift more mm conditions_rename)ltac:(lift more mn ArithmeticTypedSourceTransfer.models_rename)ltac:(lift more mq conditions_rename)ltac:(lift more mp conditions_rename)
 pt1 fund ltac:(lift more original ArithmeticSourceBinderOffsets.input_ren)lit ltac:(lift more nv ArithmeticFusedCompactVariableOrigin.typed_ren)hit head kid
 ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)).
 apply(pay J f Y e L t more kid hit head high miss ty0).
 exact(ArithmeticDevelopedEnclosingNestedBinder.at_product J(rename_parameters f T)(rn f n)(rn f D)Y L(and_left _ _ _ (and_right _ _ _ pt1))ty0 high).
Qed.

Local Lemma product_equal G a b (same:derives G(Eq a b))(prod:derives G(product a)):derives G(product b).
Proof.
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 G a _ prod);intros J f L K more head.
 rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren;eapply ArithmeticFusedPathDeclarationRecoveredProduct.put.
 eapply transitivity;[apply symmetry;exact(more _ same)|exact head].
Qed.

(** When A's immediate domain is itself a nonproduct, an arbitrary lambda
    in the right child cannot re-enter a third time at this site. *)
Theorem at_nonproduct G M N Q P T F R n D z S0 grade parent A V i u L0 K0 (b:=app(vt i)u)(pi:=binary TPi)
 (mm:derives G(conditions M))(mn:derives G(cfg N))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pt:derives G(inc P T))
 (cash:derives G(space(capacity M N Q)P))(original:derives G(inp M n D z S0 grade parent))(zs:derives G(Eq z(lam A b)))
 (nv:derives G(typed N n D V A))(ih:derives G(prior P T parent))(prod0:derives G(Eq A(pi L0 K0)))(terminal:derives G(Not(product L0))):
 ArithmeticDevelopedEnclosingVariablePayment.demand G F Q R n V i u.
Proof.
 eapply(at_request G M N Q P T F R n D z S0 grade parent A V i u mm mn mq mp pt cash original zs nv ih).
 intros J f Y e L t m _ _ head high _ typed0 prodL Z use.
 apply false_elim.
 eapply(ArithmeticDevelopedEnclosingNestedBinder.at_typed J(rename_parameters f N)(rn f n)(rn f D)(rn f V)(rn f A)L t _
 ltac:(lift m mn ArithmeticTypedSourceTransfer.models_rename)ltac:(lift m nv ArithmeticFusedCompactVariableOrigin.typed_ren)head).
 intros K g H B ca ia cb ib more mh fields.
 pose(both:=join _ _ _ _ _ m more);pose(fg:=fun j=>g(f j)).
 pose proof(both _ prod0)as eq;cbn[rename_formula]in eq;unfold pi in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose(e0:=and_left _ _ _ fields);rewrite rename_term_comp in e0.
 pose(same:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ e0)eq)).
 eapply imp_elim;[|exact(product_equal _ _ _ same ltac:(lift more prodL ArithmeticFusedPathDeclarationRecoveredProduct.product_ren))].
 pose proof(both _ terminal)as no;cbn[Not rename_formula]in no;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in no;exact no.
Qed.

Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation fund:=ArithmeticDevelopedEnclosingSiblingCall.funding.
Local Abbreviation base:=ArithmeticDevelopedEnclosingVariablePayment.base. Local Abbreviation read0:=ArithmeticTypedSourcePackets.read.
Local Opaque ArithmeticTermTowerBounds.iterate.

(** Compute both child rows in the sibling's body. Its original right
    subtree may itself be a lambda; the second typed predecessor pays the
    remaining case when the actual product domain has no further product. *)
Theorem at_paid G M N Q0 Q P T R F n D z S0 grade parent A V i u L0 K0 raw0 d
 (b:=app(vt i)u)(v:=base n V i u)(mm:derives G(conditions M))(mn:derives G(cfg N))
 (mq0:derives G(conditions Q0))(mq:derives G(conditions Q))(mp:derives G(conditions P))(mr:derives G(conditions R))(mf:derives G(conditions F))(pt:derives G(inc P T))
 (cash:derives G(space(capacity M N Q)P))(enough:derives G(fund Q R F n(normal_bound Q0)i u))
 (original:derives G(inp M n D z S0 grade parent))(zs:derives G(Eq z(lam A b)))(nv:derives G(typed N n D V A))(seen:derives G(read0 Q0 n raw0 d V))
 (tree:derives G(pure(normal_bound M)u))(ih:derives G(prior P T parent))(prod0:derives G(Eq A(binary TPi L0 K0)))(terminal:derives G(Not(product L0))):
 purchase G F n V b.
Proof.
 pose(pay:=ArithmeticDevelopedEnclosingSiblingCall.at_bound G Q R F n V(normal_bound Q0)i u(ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 seen)enough).
 pose(c:=and_left _ _ _ pay);pose(w:=and_left _ _ _ (and_right _ _ _ pay));pose(k:=and_right _ _ _ (and_right _ _ _ pay)).
 assert(h:derives G(Le(it 128 v)(it 306 v)))by(apply ArithmeticTermTowerBounds.height_monotone;lia).
 pose(norm:=ArithmeticFusedCalleeReadNormal.from_read G Q0 Q v n raw0 d V mq0 mq(transitive _ _ _ _ h(and_left _ _ _ c))(transitive _ _ _ _ h(and_right _ _ _ c))
 ltac:(unfold v,base;ArithmeticFusedZeroSelection.pick)ltac:(unfold v,base;ArithmeticFusedZeroSelection.pick)seen).
 assert(zn:derives G(nf M n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ original))];eqs).
 pose(body:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A b mm zn).
 pose(hard:=at_nonproduct G M N Q P T Q R n D z S0 grade parent A V i u L0 K0 mm mn mq mp pt cash original zs nv ih prod0 terminal).
 intros Z go;eapply(ArithmeticDevelopedEnclosingVariablePayment.at_call G Q M Q R F n V i u Z mq mm mq mr mf norm body tree
 (and_left _ _ _ c)(and_right _ _ _ c)(and_left _ _ _ w)(and_right _ _ _ w)k hard).
 intros J f y more bought;apply(go J f y more);eapply ArithmeticDevelopedEnclosingSiblingCall.at_radius;exact bought.
Qed.

Theorem at_enclosing G X K L O Q P N Q2 P2 N2 R F n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A i u L0 K0
 (M:=obs X)(body:=app(vt c)a)(sib:=app(vt i)u)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (mq2:derives G(conditions Q2))(mp2:derives G(conditions P2))(mr:derives G(conditions R))(mf:derives G(conditions F))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(pn2:derives G(inc P2 N2))
 (cash:derives G(space(budget O Q)P))(cash2:derives G(space(capacity M N Q2)P2))(enough:derives G(fund Q2 R F n(normal_bound Q)i u))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (zs:derives G(Eq z(lam A sib)))(tree:derives G(pure(normal_bound M)u))(prod0:derives G(Eq A(binary TPi L0 K0)))(terminal:derives G(Not(product L0)))
 (ih:derives G(prior P N(o 9)))(next:derives G(prior P2 N2(o 3))):ArithmeticDevelopedEnclosingVariablePayment.demand G M Q F n z c a.
Proof.
 pose(original:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 eapply(ArithmeticDevelopedEnclosingOperandTyping.at_request G X K L O Q P N F n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a mm mo mq mp ko lo so pn cash inner outer prev head ih).
 intros J f V d A1 b1 m kid _ head0 _ _ typed0.
 pose proof(m _ zs)as real;unfold sib in real;cbn[rename_formula]in real;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in real.
 pose(eq:=transitivity _ _ _ _ (symmetry _ _ _ real)head0).
 pose(s1:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq)).
 assert(tv:derives J(typed(rename_parameters f N)(rn f n)(rn f D)V(rn f A))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ typed0)];eqs|exact(and_right _ _ _ typed0)]. }
 eapply(ArithmeticDevelopedEnclosingSiblingCall.at_equal J(rename_parameters f F)(rn f n)V _ b1(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq)).
 pose proof(m _ cash2)as cover;rewrite ArithmeticFusedExposedCalleeRow.space_ren,capacity_ren in cover.
 eapply(at_paid J(rename_parameters f M)(rename_parameters f N)(rename_parameters f Q)(rename_parameters f Q2)(rename_parameters f P2)(rename_parameters f N2)(rename_parameters f R)(rename_parameters f F)
 (rn f n)(rn f D)(rn f z)(rn f(o 0))(rn f(o 2))(rn f(o 3))(rn f A)V(rn f i)(rn f u)(rn f L0)(rn f K0)V d
 ltac:(lift m mm conditions_rename)ltac:(lift m (and_left _ _ _ (and_right _ _ _ pn)) ArithmeticTypedSourceTransfer.models_rename)ltac:(lift m mq conditions_rename)
 ltac:(lift m mq2 conditions_rename)ltac:(lift m mp2 conditions_rename)ltac:(lift m mr conditions_rename)ltac:(lift m mf conditions_rename)
 ltac:(lift m pn2 ArithmeticTypedSourceTransfer.includes_rename)cover ltac:(lift m enough ArithmeticDevelopedEnclosingSiblingCall.funding_ren)
 ltac:(lift m original ArithmeticSourceBinderOffsets.input_ren)real tv(and_right _ _ _ kid)ltac:(lift m tree ArithmeticBinderSkeletonCertified.pure_rename)
 ltac:(lift m next ArithmeticFusedReturnGradeInduction.prior_ren)).
 - pose proof(m _ prod0)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - pose proof(m _ terminal)as h;cbn[Not rename_formula]in h;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in h;exact h.
Qed.
End ArithmeticDevelopedEnclosingSecondOperand.
Print Assumptions ArithmeticDevelopedEnclosingSecondOperand.at_fields.
Print Assumptions ArithmeticDevelopedEnclosingSecondOperand.at_sibling.
Print Assumptions ArithmeticDevelopedEnclosingSecondOperand.at_site.
Print Assumptions ArithmeticDevelopedEnclosingSecondOperand.at_request.
Print Assumptions ArithmeticDevelopedEnclosingSecondOperand.at_nonproduct.
Print Assumptions ArithmeticDevelopedEnclosingSecondOperand.at_paid.
Print Assumptions ArithmeticDevelopedEnclosingSecondOperand.at_enclosing.
