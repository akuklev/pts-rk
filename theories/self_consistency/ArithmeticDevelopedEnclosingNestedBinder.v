(** The high operand which re-enters an enclosing lambda has an original
    retained binder. Its computed annotation is literally the domain of the
    sibling's own annotation. Expose their common fields at this call. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram
 ArithmeticFusedLambdaComponents ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticFusedCompactVariableOrigin ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCapturedBetaEndpoint ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticDevelopedEnclosingOperandTyping ArithmeticDevelopedEnclosingArgumentOrigin ArithmeticDevelopedEnclosingVariablePayment
 ArithmeticFusedRetainedLambda ArithmeticNormalizedApplicationOrigin ArithmeticFusedZeroHead ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedExposedCalleeRow ArithmeticFusedReturnGradeInduction ArithmeticCapturedBinderRows ArithmeticDevelopedEnclosingPayment
 ArithmeticDevelopedEnclosingOperator ArithmeticBinderSkeletonCertified ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedEnclosingNestedBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ls:=ArithmeticFusedLambdaComponents.fields.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation vt:=(unary TVar). Local Abbreviation xt:=(binary GExtend). Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation raw Q p xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))p xs).
Local Abbreviation kept Q:=(ArithmeticFusedRetainedLambda.retained(syntax_bound Q)(syntax_table Q)).
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts. Local Abbreviation purchase:=ArithmeticDevelopedEnclosingVariablePayment.purchase.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

(** A return IH provides a joint original/normal model, even if the
    recipient has no worker tables. Construct an observer for inversion. *)
Theorem at_model G N n D V A Z (mn:derives G(models N))(t:derives G(typed N n D V A))
 (go:forall J f H,mv G J f->derives J(conditions H)->derives J(typed H(rn f n)(rn f D)(rn f V)(rn f A))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(w:=Add(syntax_bound N)(normal_bound N)).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J f R T B K m _ _ _ _ mh.
 pose(H:=ArithmeticTypedModelSyntax.instance(rn f w)R T B K).
 assert(inside:derives J(inc(rename_parameters f N)H)).
 {apply and_intro;[lift m mn ArithmeticTypedSourceTransfer.models_rename|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mh)|apply and_intro]].
  - eapply transitive;[apply(m(Le(syntax_bound N)w));apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTypedModelSyntax.syntax_cover].
  - eapply transitive;[apply(m(Le(normal_bound N)w));apply ArithmeticDigitBounds.extend_left|apply ArithmeticTypedModelSyntax.normal_cover]. }
 apply(go J f H m mh);apply and_intro.
 - eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inside);lift m (and_left _ _ _ t) ArithmeticTypedEnvironmentSyntax.typing_rename.
 - eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ inside);lift m (and_right _ _ _ t) ArithmeticHereditaryNormalSyntax.normal_rename.
Qed.

Theorem at_typed G N n D V A L t Z (mn:derives G(models N))(typing:derives G(typed N n D V A))(head:derives G(Eq V(lam L t)))
 (go:forall J f H B ca ia cb ib,mv G J f->derives J(conditions H)->
 derives J(ls H(rn f n)(rn f D)(rn f L)(rn f t)(rn f A)B ca ia cb ib)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(at_model G N n D V A Z mn typing);intros J f H m mh tv.
 pose proof(m _ head)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 assert(ty0:derives J(ty H(rn f n)(rn f D)(lam(rn f L)(rn f t))(rn f A)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ tv)];eqs).
 assert(nh:derives J(nf H(rn f n)(lam(rn f L)(rn f t))))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ tv)];eqs).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 5(normal_bound H));[|exact(ArithmeticFusedLambdaComponents.expose _ _ _ _ _ _ _ mh ty0 nh)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 match goal with |-derives (?F::?C) _=>pose(g:=fun i=>5+i);pose(K:=F::C);pose(next:=ArithmeticSourceModelWitnesses.under_block 5 J(normal_bound H)F);pose(decl:=here C F)end.
 apply(go K _ (rename_parameters g H)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)(join _ _ _ _ _ m next)ltac:(lift next mh conditions_rename)).
 assert(decl0:derives K(ls(rename_parameters g H)(rn g(rn f n))(rn g(rn f D))(rn g(rn f L))(rn g(rn f t))(rn g(rn f A))(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)))by exact decl.
 repeat rewrite rename_term_comp in decl0;exact decl0.
Qed.

Theorem at_product G N n D V A (mn:derives G(models N))(tv:derives G(typed N n D V A))(lv:derives G(lambda V)):derives G(prod A).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 V);[|exact lv];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(f:=fun i=>2+i);pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G V F);pose(head:=here C F)end.
 rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
 eapply(at_typed J(rename_parameters f N)(rn f n)(rn f D)(rn f V)(rn f A)(Var 1)(Var 0)_
 ltac:(lift m mn ArithmeticTypedSourceTransfer.models_rename)ltac:(lift m tv ArithmeticFusedCompactVariableOrigin.typed_ren)head).
 intros K g H B ca ia cb ib next mh fields;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren.
 eapply ArithmeticFusedPathDeclarationRecoveredProduct.put;exact(and_left _ _ _ fields).
Qed.

Definition output G O Q i0 D c a C n E z V A b Z:=forall J f U B ca ia cb ib raw0 h script L t H K da di db dj,
 mv G J f->derives J(parts(rename_parameters f O)(rn f i0)(rn f D)(vt(rn f c))(rn f a)(rn f C)U B ca ia cb ib raw0 h script)->
 derives J(Eq(rn f V)(lam L t))->derives J(lambda(rn f a))->derives J(kept(rename_parameters f Q)Zero(rn f z)(rn f a)L t)->
 derives J(conditions H)->derives J(ls H(rn f n)(rn f E)L t(rn f A)K da di db dj)->
 derives J(Eq(rn f z)(lam(rn f A)(rn f b)))->derives J(Le(Succ L)(rn f A))->derives J(Le(Succ K)(rn f A))->derives J(Le(Succ(rn f A))(rn f z))->derives J(rename_formula f Z).

Theorem at_origin G O Q N n E ann c a T z V e A b Z (mo:derives G(conditions O))(mq:derives G(conditions Q))(mn:derives G(models N))
 (old:derives G(ty O(Succ n)(xt E ann)(app(vt c)a)T))(normal:derives G(nf O(Succ n)(app(vt c)a)))
 (kid:derives G(row Q n Zero z a V e V))(hit:derives G(raw Q Natural[c;Zero]))(shape:derives G(Eq z(lam A b)))
 (lv:derives G(lambda V))(tv:derives G(typed N n E V A))(go:output G O Q(Succ n)(xt E ann)c a T n E z V A b Z):derives G Z.
Proof.
 pose(nu:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo normal).
 pose(w:=ArithmeticDevelopedEnclosingArgumentOrigin.at_body G O Q(Succ n)(xt E ann)c a T Zero z V mo mq old nu hit(and_left _ _ _ kid)lv).
 eapply(w Z);intros J f U B ca ia cb ib raw0 h script L t m prior head original hist.
 eapply(at_typed J(rename_parameters f N)(rn f n)(rn f E)(rn f V)(rn f A)L t(rename_formula f Z)
 ltac:(lift m mn ArithmeticTypedSourceTransfer.models_rename)ltac:(lift m tv ArithmeticFusedCompactVariableOrigin.typed_ren)head).
 intros K g H K0 da di db dj next mh facets;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(both:=join _ _ _ _ _ m next);pose(fg:=fun i=>g(f i)).
 pose proof(next _ prior)as src;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticArgumentPruning.unary_rename in src;repeat rewrite rename_term_comp in src.
 pose proof(next _ head)as equ;cbn[rename_formula]in equ;rewrite ArithmeticBinaryConstructors.binary_rename,rename_term_comp in equ.
 pose proof(next _ original)as orig;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,rename_term_comp in orig.
 pose proof(next _ hist)as kept0;rewrite ArithmeticFusedRetainedLambda.retained_ren in kept0;change(syntax_bound(rename_parameters f Q))with(rn f(syntax_bound Q))in kept0;change(syntax_table(rename_parameters f Q))with(rn f(syntax_table Q))in kept0;repeat rewrite rename_term_comp in kept0.
 repeat rewrite rename_term_comp in facets.
 eapply(go K fg (rn g U)(rn g B)(rn g ca)(rn g ia)(rn g cb)(rn g ib)(rn g raw0)(rn g h)(rn g script)(rn g L)(rn g t)H K0 da di db dj both src equ orig kept0 mh facets).
 - pose proof(both _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh;exact sh.
 - eapply right_equality;[apply symmetry;exact(and_left _ _ _ facets)|apply ArithmeticBinaryConstructors.first_bound].
 - eapply right_equality;[apply symmetry;exact(and_left _ _ _ facets)|apply ArithmeticBinaryConstructors.second_bound].
 - apply(both(Le(Succ A)z));eapply right_equality;[apply symmetry;exact shape|apply ArithmeticBinaryConstructors.first_bound].
Qed.

Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation space:=ArithmeticFusedExposedCalleeRow.space.
Local Abbreviation budget:=ArithmeticDevelopedEnclosingOperandTyping.budget. Local Abbreviation ih0:=ArithmeticFusedReturnGradeInduction.prior.
Theorem at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A b V e Z
 (M:=obs X)(body:=app(vt c)a)(mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (shape:derives G(Eq z(lam A b)))(hit:derives G(raw Q Natural[c;Zero]))(kid:derives G(row Q n Zero z a V e V))
 (ih:derives G(ih0 P N(o 9)))(lv:derives G(lambda V))
 (go:output G O Q(Succ n)(xt D ann)c a(o 1)n D z V A b Z):derives G Z.
Proof.
 pose(tv:=ArithmeticDevelopedEnclosingOperandTyping.at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A b V e
 mm mo mq mp ko lo so pn cash inner outer prev head shape hit kid ih).
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body
 mm mo ko lo so inner outer prev head).
 pose(form:=and_right _ _ _ (and_right _ _ _ binder)).
 pose(src:=and_right _ _ _ (and_right _ _ _ form)).
 exact(at_origin G O Q N n D ann c a(o 1)z V e A b Z mo mq(and_left _ _ _ (and_right _ _ _ pn))(and_left _ _ _ src)(and_right _ _ _ src)kid hit shape lv tv go).
Qed.
Theorem at_nonproduct G X K L O Q P N R n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A b
 (M:=obs X)(body:=app(vt c)a)(mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (ih:derives G(ih0 P N(o 9)))
 (shape:derives G(Eq z(lam A b)))(absent:derives G(Not(prod A))):ArithmeticDevelopedEnclosingVariablePayment.demand G M Q R n z c a.
Proof.
 eapply(ArithmeticDevelopedEnclosingOperandTyping.at_request G X K L O Q P N R n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a
 mm mo mq mp ko lo so pn cash inner outer prev head ih).
 intros J f V e A1 b1 more kid hit z1 arg miss tv Z go;apply false_elim.
 pose proof(more _ shape)as z0;cbn[rename_formula]in z0;rewrite ArithmeticBinaryConstructors.binary_rename in z0.
 pose(same:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ (transitivity _ _ _ _ (symmetry _ _ _ z1)z0)).
 assert(tv0:derives J(typed(rename_parameters f N)(rn f n)(rn f D)V(rn f A))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ tv)];eqs|exact(and_right _ _ _ tv)]. }
 eapply imp_elim;[|exact(at_product J(rename_parameters f N)(rn f n)(rn f D)V(rn f A)
  ltac:(lift more (and_left _ _ _ (and_right _ _ _ pn)) ArithmeticTypedSourceTransfer.models_rename)tv0 arg)].
 pose proof(more _ absent)as no;cbn[Not rename_formula]in no;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in no;exact no.
Qed.
End ArithmeticDevelopedEnclosingNestedBinder.
Print Assumptions ArithmeticDevelopedEnclosingNestedBinder.at_model.
Print Assumptions ArithmeticDevelopedEnclosingNestedBinder.at_typed.
Print Assumptions ArithmeticDevelopedEnclosingNestedBinder.at_product.
Print Assumptions ArithmeticDevelopedEnclosingNestedBinder.at_origin.
Print Assumptions ArithmeticDevelopedEnclosingNestedBinder.at_site.
Print Assumptions ArithmeticDevelopedEnclosingNestedBinder.at_nonproduct.
