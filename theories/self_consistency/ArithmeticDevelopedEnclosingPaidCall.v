(** Compose a paid substitution into a known sibling binder with the
    actual surrounding variable-headed call. The right child keeps its
    arbitrary raw term and read endpoint, and the variable row is computed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticNormalizedProgram ArithmeticFusedCompactVariableOrigin ArithmeticFusedExposedCalleeRow ArithmeticFusedReturnGradeInduction
 ArithmeticDevelopedEnclosingContinuation ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingReplay ArithmeticDevelopedSignedEnclosingReturn ArithmeticFusedFixedStandardRead ArithmeticLiftedPassAgreementEffects ArithmeticWorkerBodyParallelProgram
 ArithmeticAdditionOrder
 ArithmeticDevelopedEnclosingDomainStep ArithmeticDevelopedEnclosingSiblingEndpoint ArithmeticPrefixRules ArithmeticCapturedBetaEndpoint ArithmeticFusedSymbolicLambdaReturn
 ArithmeticDevelopedEnclosingOperandEndpoint ArithmeticDevelopedEnclosingSecondOperand ArithmeticDevelopedNeutralRows ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticDevelopedEnclosingOperandTyping ArithmeticDevelopedEnclosingNestedBinder ArithmeticDevelopedEnclosingVariablePayment ArithmeticDevelopedParentCallee
 ArithmeticDevelopedEnclosingSiblingCall ArithmeticFusedCalleeReadNormal ArithmeticTypedSourcePackets ArithmeticFusedCalleeReceipt ArithmeticDevelopedEnclosingApplicationPayment ArithmeticSourceSubstitutionReadbackPrice ArithmeticTermTowerBounds ArithmeticFusedRetainedCalleeFormation ArithmeticRankedLookupInterfaces ArithmeticFusedZeroHead ArithmeticFusedZeroSelection
 ArithmeticSourceBinderOffsets ArithmeticCapturedBinderRows ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEnclosingPayment
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCapturedLowerEntry ArithmeticBinderSkeletonCertified.
Module ArithmeticDevelopedEnclosingPaidCall.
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
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation base:=ArithmeticDevelopedEnclosingVariablePayment.base.
Local Abbreviation cap:=ArithmeticDevelopedEnclosingApplicationPayment.cap. Local Abbreviation price:=ArithmeticDevelopedEnclosingApplicationPayment.price.
Local Abbreviation charged:=ArithmeticFusedCalleeReceipt.priced. Local Abbreviation book:=ArithmeticDevelopedEnclosingApplicationPayment.booking.
Local Abbreviation rd:=ArithmeticTypedSourcePackets.read. Local Opaque ArithmeticTermTowerBounds.iterate.

Lemma from_row G R n V t y (row0:derives G(charged R(normal_bound R)n V t y)):purchase G R n V t.
Proof.
 intros W go;eapply(ArithmeticFusedCalleeReceipt.open_pair G R(normal_bound R)n V t y W row0).
 intros J f raw0 e more br be pair;apply(go J f(rn f y)more);exact(ArithmeticFusedCalleeReceipt.pack _ _ _ _ _ _ _ raw0 e br be pair).
Qed.

Lemma at_known G Q R n z c F l V A t y (mq:derives G(conditions Q))(left:derives G(row Q n Zero z(vt c)F l F))
 (sh:derives G(Eq z(lam A t)))(paid:derives G(charged R(normal_bound R)n V t y)):book G R n V F.
Proof.
 intros J f A1 b W m hd use.
 pose proof(m _ left)as op;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticArgumentPruning.unary_rename in op.
 pose(hit:=ArithmeticDevelopedEnclosingVariablePayment.selected J(rename_parameters f Q)(rn f n)(rn f z)(rn f c)(rn f F)(rn f l)A1 b ltac:(lift m mq conditions_rename)op hd).
 pose proof(m _ sh)as known;cbn[rename_formula]in known;rewrite ArithmeticBinaryConstructors.binary_rename in known.
 pose(eq:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ known)(and_right _ _ _ hit))).
 eapply(ArithmeticDevelopedEnclosingSiblingCall.at_equal _ _ _ _ _ _ eq(from_row J(rename_parameters f R)(rn f n)(rn f V)(rn f t)(rn f y)ltac:(lift m paid ArithmeticFusedCalleeReceipt.priced_ren))W).
 intros B g v more actual;apply(use B g v more);exact actual.
Qed.

(** One application of this rule moves an inner purchase back through
    one enclosing body. Its input fee also covers the unselected head. *)
Theorem at_call G O M Q R H n z A b c a raw0 e V (v:=base n z c a)
 (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (normal:derives G(nf O(Succ n)(app(vt c)a)))(nz:derives G(nf M n z))(zs:derives G(Eq z(lam A b)))
 (kid:derives G(row Q n Zero z a raw0 e V))(sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
 (cash:derives G(price H(cap Q(normal_bound R))))(inner:purchase G R n V b):purchase G H n z(app(vt c)a).
Proof.
 intros W go;eapply(inner W);intros J f y m receipt.
 pose proof(m _ normal)as norm;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in norm.
 eapply(ArithmeticDevelopedEnclosingOperandEndpoint.at_variable J(rename_parameters f O)(rename_parameters f M)(rename_parameters f Q)(rn f n)(rn f z)(rn f c)(rn f a)(rename_formula f W)
 ltac:(lift m mo conditions_rename)ltac:(lift m mm conditions_rename)ltac:(lift m mq conditions_rename)norm ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename)).
 - pose proof(m _ sy)as fee;cbn[rename_formula]in fee;unfold v in fee;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticDevelopedEnclosingVariablePayment.base_ren in fee;exact fee.
 - pose proof(m _ au)as fee;cbn[rename_formula]in fee;unfold v in fee;rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticDevelopedEnclosingVariablePayment.base_ren in fee;exact fee.
 - intros B g F l more left;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(both:=join _ _ _ _ _ m more);pose(fg:=fun j=>g(f j)).
   rewrite ArithmeticCapturedBetaEndpoint.model_comp in left;repeat rewrite rename_term_comp in left.
   pose proof(more _ receipt)as paid;rewrite ArithmeticFusedCalleeReceipt.priced_ren,ArithmeticCapturedBetaEndpoint.model_comp in paid;repeat rewrite rename_term_comp in paid.
   pose proof(both _ zs)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
   pose proof(both _ cash)as bill;unfold price in bill;rewrite ArithmeticDevelopedEnclosingReplay.price_ren,ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in bill.
   eapply(ArithmeticDevelopedEnclosingApplicationPayment.at_children B(rename_parameters fg Q)(rename_parameters fg R)(rename_parameters fg H)(rn fg n)(rn fg z)(vt(rn fg c))
    (rn fg a)F l F(rn fg raw0)(rn fg e)(rn fg V)(rename_formula fg W)
    ltac:(lift both mq conditions_rename)ltac:(lift both mr conditions_rename)ltac:(lift both mh conditions_rename)bill left
    ltac:(lift both kid ArithmeticCapturedBinderRows.row_ren)(at_known B(rename_parameters fg Q)(rename_parameters fg R)(rn fg n)(rn fg z)(rn fg c)F l(rn fg V)(rn fg A)(rn fg b)(rn g y)
    ltac:(lift both mq conditions_rename)left sh paid)).
   intros E k result last got;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply(go E _ result(join _ _ _ _ _ both last));rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
   pose(radius:=ArithmeticDevelopedEnclosingSiblingCall.at_radius _ _ _ _ _ _ _ got).
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in radius;repeat rewrite rename_term_comp in radius;exact radius.
Qed.
(** The only recursive purchase for an arbitrary right-child row occurs
    when the actual enclosing variable selects the replacement lambda. *)
Definition selected G Q R n z c V:=forall J f A t,mv G J f->derives J(raw(rename_parameters f Q)Natural[rn f c;Zero])->
 derives J(Eq(rn f z)(lam A t))->purchase J(rename_parameters f R)(rn f n)(rn f V)t.

Theorem at_lookup G O M Q R H n z c a raw0 e V (v:=base n z c a)
 (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (normal:derives G(nf O(Succ n)(app(vt c)a)))(nz:derives G(nf M n z))(kid:derives G(row Q n Zero z a raw0 e V))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
 (cash:derives G(price H(cap Q(normal_bound R))))(on_hit:selected G Q R n z c V):purchase G H n z(app(vt c)a).
Proof.
 intros W go;eapply(ArithmeticDevelopedEnclosingOperandEndpoint.at_variable G O M Q n z c a W mo mm mq normal nz sy au).
 intros J f F d move left.
 pose proof(move _ cash)as bill;unfold price in bill;rewrite ArithmeticDevelopedEnclosingReplay.price_ren,ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in bill.
 eapply(ArithmeticDevelopedEnclosingApplicationPayment.at_children J(rename_parameters f Q)(rename_parameters f R)(rename_parameters f H)(rn f n)(rn f z)(vt(rn f c))(rn f a)F d F(rn f raw0)(rn f e)(rn f V)(rename_formula f W)
 ltac:(lift move mq conditions_rename)ltac:(lift move mr conditions_rename)ltac:(lift move mh conditions_rename)bill left ltac:(lift move kid ArithmeticCapturedBinderRows.row_ren)).
 - intros B g A t Z later hd use;pose(both:=join _ _ _ _ _ move later);pose(fg:=fun i=>g(f i)).
   pose proof(later _ left)as left0;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticArgumentPruning.unary_rename in left0;repeat rewrite rename_term_comp in left0.
   pose(hit:=ArithmeticDevelopedEnclosingVariablePayment.selected B(rename_parameters fg Q)(rn fg n)(rn fg z)(rn fg c)(rn g F)(rn g d)A t ltac:(lift both mq conditions_rename)left0 hd).
   eapply(on_hit B fg A t both(and_left _ _ _ hit)(and_right _ _ _ hit)Z).
   intros E k y m paid;apply(use E k y m).
   rewrite !ArithmeticCapturedBetaEndpoint.model_comp;repeat rewrite rename_term_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in paid;repeat rewrite rename_term_comp in paid.
   change (normal_bound(rename_parameters fg R))with(rn fg(normal_bound R))in paid;rewrite rename_term_comp in paid.
   change (normal_bound(rename_parameters f R))with(rn f(normal_bound R));rewrite rename_term_comp;exact paid.
 - intros B g y more got;rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go B _ y(join _ _ _ _ _ move more)).
   rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename.
   pose(radius:=ArithmeticDevelopedEnclosingSiblingCall.at_radius _ _ _ _ _ _ _ got).
   rewrite ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in radius;repeat rewrite rename_term_comp in radius;exact radius.
Qed.

(** A missed variable pays immediately from the actual right-child read. *)
Theorem at_miss G O M Q R H n z c a raw0 e V (v:=base n z c a)
 (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (normal:derives G(nf O(Succ n)(app(vt c)a)))(nz:derives G(nf M n z))(kid:derives G(row Q n Zero z a raw0 e V))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
 (cash:derives G(price H(cap Q(normal_bound R))))(miss:derives G(Not(raw Q Natural[c;Zero]))):purchase G H n z(app(vt c)a).
Proof.
 eapply(at_lookup G O M Q R H n z c a raw0 e V mo mm mq mr mh normal nz kid sy au cash).
 intros J f A t m hit _ W go;apply false_elim;eapply imp_elim;[|exact hit].
 pose proof(m _ miss)as no;cbn[Not rename_formula]in no;rewrite fact_rename in no;exact no.
Qed.

Definition cover Q n V i u:=let v:=base n V i u in And(Le(it 306 v)(syntax_bound Q))(Le(it 306 v)(normal_bound Q)).
Lemma at_bound G Q n V X i u (size:derives G(Le V X))(room:derives G(cover Q n X i u)):derives G(cover Q n V i u).
Proof.
 assert(s:derives G(Le(it 306(base n V i u))(it 306(base n X i u))))by(apply ArithmeticTermTowerBounds.monotone,ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.left_monotone;exact size).
 apply and_intro;[exact(transitive _ _ _ _ s(and_left _ _ _ room))|exact(transitive _ _ _ _ s(and_right _ _ _ room))].
Qed.

Local Lemma observed G Q0 Q n V i u raw0 d (v:=base n V i u)(mq0:derives G(conditions Q0))(mq:derives G(conditions Q))
 (seen:derives G(rd Q0 n raw0 d V))(room:derives G(cover Q n V i u)):derives G(nf Q n V).
Proof.
 assert(cut:derives G(Le(it 128 v)(it 306 v)))by(apply ArithmeticTermTowerBounds.height_monotone;lia).
 exact(ArithmeticFusedCalleeReadNormal.from_read G Q0 Q v n raw0 d V mq0 mq(transitive _ _ _ _ cut(and_left _ _ _ room))(transitive _ _ _ _ cut(and_right _ _ _ room))
 ltac:(unfold v,base;ArithmeticFusedZeroSelection.pick)ltac:(unfold v,base;ArithmeticFusedZeroSelection.pick)seen).
Qed.

Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Lemma ret_ren K L n D x C r a b i j g w h y f:rename_formula f(ret K L n D x C r a b i j g w h y)=
 ret(rename_parameters f K)(rename_parameters f L)(rn f n)(rn f D)(rn f x)(rn f C)(rr f r)(rn f a)(rn f b)(rn f i)(rn f j)(rn f g)(rn f w)(rn f h)(rn f y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Section Registered.
Context {G X K L O Q P N Q2 P2 N2 Q3 P3 N3 n D fn x z C T r o a0 b0 i0 j0 g0 w h0 endpoint ann c a A i u L1 j a3 E t raw0 d V raw2 e Y raw3 e3 W}
 (M:=obs X)(body:=app(vt c)a)(sib:=app(vt i)u)(next_body:=app(vt j)a3)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (mq2:derives G(conditions Q2))(mp2:derives G(conditions P2))(mq3:derives G(conditions Q3))(mp3:derives G(conditions P3))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(pn2:derives G(inc P2 N2))(pn3:derives G(inc P3 N3))
 (cash:derives G(space(budget O Q)P))(cash2:derives G(space(ArithmeticDevelopedEnclosingSecondOperand.capacity M N Q2)P2))(cash3:derives G(space(ArithmeticDevelopedEnclosingDomainStep.payment M N N2 Q3)P3))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (zs:derives G(Eq z(lam A sib)))(vs:derives G(Eq V(lam L1 next_body)))(ys:derives G(Eq Y(lam E t)))
 (hit:derives G(raw Q Natural[c;Zero]))(first:derives G(row Q n Zero z a raw0 d V))
 (hit2:derives G(raw Q2 Natural[i;Zero]))(second:derives G(row Q2 n Zero V u raw2 e Y))
 (hit3:derives G(raw Q3 Natural[j;Zero]))(third:derives G(row Q3 n Zero Y a3 raw3 e3 W))
 (ih:derives G(prior P N(o 9)))(ih2:derives G(prior P2 N2(o 3)))(ih3:derives G(prior P3 N3(o 3))).
Context {R3 H3 H2 F}
 (mr3:derives G(conditions R3))(mh3:derives G(conditions H3))(mh2:derives G(conditions H2))(mf:derives G(conditions F))
 (fund3:derives G(ArithmeticDevelopedEnclosingSiblingCall.funding Q3 R3 H3 n(normal_bound Q2)j a3))
 (cover2:derives G(cover Q2 n(normal_bound Q)i u))(fund2:derives G(price H2(cap Q2(normal_bound H3))))
 (cover1:derives G(cover Q n z c a))(fund1:derives G(price F(cap Q(normal_bound H2)))).
Let sizeV:=ArithmeticSourceSubstitutionReadbackPrice.read_field G Q n raw0 d V 3(and_right _ _ _ first).
Let sizeY:=ArithmeticSourceSubstitutionReadbackPrice.read_field G Q2 n raw2 e Y 3(and_right _ _ _ second).
Let room2:=at_bound G Q2 n V(normal_bound Q)i u sizeV cover2.
Let room3:=ArithmeticDevelopedEnclosingSiblingCall.at_bound G Q3 R3 H3 n Y(normal_bound Q2)j a3 sizeY fund3.
Local Lemma first_normal:derives G(nf Q2 n V).
Proof. exact(observed G Q Q2 n V i u raw0 d mq mq2(and_right _ _ _ first)room2). Qed.
Local Lemma second_normal:derives G(nf Q3 n Y).
Proof. exact(observed G Q2 Q3 n Y j a3 raw2 e mq2 mq3(and_right _ _ _ second)(and_left _ _ _ room3)). Qed.

(** Recompose the three different child rows, in order from the innermost
    binder to the returned body's first enclosing application. *)
Theorem at_charge (last:purchase G R3 n W t):purchase G F n z body.
Proof.
 assert(vh:derives G(nf Q2 n(lam L1 next_body)))by(eapply ArithmeticFactTransport.transport;[|exact first_normal];eqs).
 pose(normal3:=ArithmeticFusedZeroHead.second G Q2 ArithmeticBinaryConstructors.LamNode n L1 next_body mq2 vh).
 pose(v3:=and_left _ _ _ room3).
 pose(third0:=at_call G Q2 Q3 Q3 R3 H3 n Y E t j a3 raw3 e3 W mq2 mq3 mq3 mr3 mh3 normal3 second_normal ys third
  (and_left _ _ _ v3)(and_right _ _ _ v3)(and_right _ _ _ (and_right _ _ _ room3))last).
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(nz:=and_right _ _ _ (and_left _ _ _ src)).
 assert(zh:derives G(nf M n(lam A sib)))by(eapply ArithmeticFactTransport.transport;[|exact nz];eqs).
 pose(normal2:=ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.LamNode n A sib mm zh).
 pose(second0:=at_call G M Q2 Q2 H3 H2 n V L1 next_body i u raw2 e Y mm mq2 mq2 mh3 mh2 normal2 first_normal vs second
 (and_left _ _ _ room2)(and_right _ _ _ room2)fund2 third0).
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w h0 endpoint ann body mm mo ko lo so inner outer prev head).
 pose(sub:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ binder)))).
 exact(at_call G O M Q H2 F n z A sib c a raw0 d V mo mm mq mh2 mf(and_right _ _ _ sub)nz zs first(and_left _ _ _ cover1)(and_right _ _ _ cover1)fund1 second0).
Qed.

(** A nonproduct at the third actual annotation rules out a lambda at the
    third read endpoint. Earlier domains may themselves be products. *)
Theorem at_positive (terminal:derives G(Not(product E))):purchase G F n z body.
Proof.
 pose(typed0:=ArithmeticDevelopedEnclosingDomainStep.at_site G X K L O Q P N Q2 P2 N2 Q3 P3 N3 n D fn x z C T r o a0 b0 i0 j0 g0 w h0 endpoint ann c a A i u L1 j a3 E t raw0 d V raw2 e Y raw3 e3 W
 mm mo mq mp mq2 mp2 mq3 mp3 ko lo so pn pn2 pn3 cash cash2 cash3 inner outer prev head zs vs ys hit first hit2 second hit3 third ih ih2 ih3).
 assert(no:derives G(Not(lambda W))).
 {apply imp_intro;apply false_elim;eapply imp_elim;[apply under;exact terminal|].
  exact(ArithmeticDevelopedEnclosingNestedBinder.at_product (lambda W::G)N3 n D W E(under _ _ _ (and_left _ _ _ (and_right _ _ _ pn3)))(under _ _ _ typed0)(here G(lambda W))). }
 pose(cap3:=and_left _ _ _ (and_right _ _ _ room3)).
 exact(at_charge(ArithmeticDevelopedEnclosingSiblingEndpoint.at_neutral G Q3 R3 n Y E t raw3 e3 W mq3 mr3 second_normal ys(and_right _ _ _ third)no
 (and_left _ _ _ cap3)(and_right _ _ _ cap3))).
Qed.
Section Frame.
Context {U S F0 q s child mark phys mark1 whole mark2 l}
 (total:=ArithmeticDevelopedEnclosingReplay.budget n whole ann body z l(o 8)(normal_bound F)(normal_bound F))
 (fo:derives G(inc F O))(cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price F O))(parent_ih:derives G(prior O S(o 9)))
 (mf0:derives G(conditions F0))(mu:derives G(conditions U))(fund:derives G(ArithmeticDevelopedEnclosingContinuation.price U total))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (frame:ArithmeticDevelopedSignedEnclosingReturn.placement G q(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead)s n child mark z(o 12)phys mark1 whole mark2)
 (left:derives G(ArithmeticFusedFixedStandardRead.receipt F0 l n phys endpoint)).
Definition reply Z:=forall J f y raw1 h,mv G J f->derives J(ArithmeticFusedFixedStandardRead.receipt(rename_parameters f U)(it 2202(rn f total))(rn f n)(rn f whole)y)->
 derives J(ret(rename_parameters f O)(rename_parameters f S)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)(rn f ann)(rn f body)
 (rn f(o 3))(rn f(o 5))(rn f(o 9))raw1 h y)->derives J(rename_formula f Z).

Theorem at_frame Z (settled:purchase G F n z body)(go:reply Z):derives G Z.
Proof.
 pose(right:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D(app fn x)z T o(s 8)(s 10)mm outer valid
  (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
 pose(fe:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 pose(pe:=ArithmeticDevelopedSignedEnclosingReturn.parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(stored:derives G(Eq(app phys(s 8))whole))by(eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact fe|apply eq_reflexivity]|exact pe]).
 eapply(settled Z); intros J f y more bought.
 eapply(ArithmeticFusedCalleeReceipt.open_pair J(rename_parameters f F)(rn f(normal_bound F))(rn f n)(rn f z)(rn f body)y(rename_formula f Z)bought).
 intros B0 g raw1 h later bu bh pair;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later);pose(fg:=fun i=>g(f i)).
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in pair;repeat rewrite rename_term_comp in pair.
 rewrite rename_term_comp in bu,bh.
 pose(K1:=rename_parameters fg F);pose(found:=ArithmeticFusedCalleeReceipt.pack B0 K1(rn fg(normal_bound F))(rn fg n)(rn fg z)(rn fg body)(rn g y)raw1 h bu bh pair).
 pose proof(both _ outer)as src1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src1.
 pose proof(both _ head)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 pose proof(both _ stored)as eq;cbn[rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 eapply(go B0 fg(rn g y)raw1 h both).
 - unfold total;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren.
   eapply(ArithmeticDevelopedEnclosingContinuation.at_booked B0(rename_parameters fg F0)(rename_parameters fg M)K1(rename_parameters fg U)
   (rn fg n)(rn fg phys)(rn fg(s 8))(rn fg whole)(rn fg endpoint)(rn fg ann)(rn fg body)(rn fg z)(rn fg l)(rn fg(o 8))(rn fg(normal_bound F))(rn g y)(normal_bound K1)).
   + lift both mf0 conditions_rename.
   + lift both mm conditions_rename.
   + lift both mf conditions_rename.
   + lift both mu conditions_rename.
   + pose proof(both _ fund)as pay;rewrite ArithmeticDevelopedEnclosingContinuation.price_ren in pay;unfold total in pay;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren in pay;exact pay.
   + lift both left ArithmeticFusedFixedStandardRead.receipt_ren.
   + exact sh.
   + lift both right ArithmeticTypedSourcePackets.read_rename.
   + exact eq.
   + exact found.
   + apply reflexive.
   + exact(ArithmeticSourceSubstitutionReadbackPrice.read_field B0 K1(rn fg n)raw1 h(rn g y)3(and_right _ _ _ pair)).
 - exact(ArithmeticDevelopedEnclosingOperator.at_application B0(ArithmeticSelectedStampWitness.ren fg X)(rename_parameters fg K)(rename_parameters fg L)
  (rename_parameters fg O)K1(rename_parameters fg S)(rn fg n)(rn fg D)(rn fg fn)(rn fg x)(rn fg z)(rn fg C)(rn fg T)(rr fg r)(rr fg o)
  (rn fg a0)(rn fg b0)(rn fg i0)(rn fg j0)(rn fg g0)(rn fg w)(rn fg h0)(rn fg endpoint)(rn fg ann)(rn fg body)raw1 h(rn g y)
  ltac:(lift both mm conditions_rename)ltac:(lift both mo conditions_rename)ltac:(lift both mf conditions_rename)
  ltac:(lift both ko ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both lo ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift both so ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both fo ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift both cost ArithmeticFusedSymbolicLambdaReturn.price_ren)ltac:(lift both inner ArithmeticOriginalApplicationOccurrences.origin_ren)src1
  ltac:(lift both prev ret_ren)sh pair ltac:(lift both parent_ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.

Theorem at_kept Z (terminal:derives G(Not(product E)))(go:reply Z):derives G Z.
Proof. exact(at_frame Z(at_positive terminal)go). Qed.
End Frame.
End Registered.
End ArithmeticDevelopedEnclosingPaidCall.
Print Assumptions ArithmeticDevelopedEnclosingPaidCall.from_row.
Print Assumptions ArithmeticDevelopedEnclosingPaidCall.at_known.
Print Assumptions ArithmeticDevelopedEnclosingPaidCall.at_call.
Print Assumptions ArithmeticDevelopedEnclosingPaidCall.at_charge.
Print Assumptions ArithmeticDevelopedEnclosingPaidCall.at_positive.
Print Assumptions ArithmeticDevelopedEnclosingPaidCall.at_frame.
Print Assumptions ArithmeticDevelopedEnclosingPaidCall.at_kept.
Print Assumptions ArithmeticDevelopedEnclosingPaidCall.at_lookup.
Print Assumptions ArithmeticDevelopedEnclosingPaidCall.at_miss.
