(** Recover the source typing at the first application underneath any
    finite enclosing suffix. The registered strict grade then types its
    right read endpoint at the actual sibling annotation on selection. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFusedZeroHead ArithmeticCapturedBinderRows ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax
 ArithmeticFusedCompactVariableOrigin ArithmeticNormalizedApplicationOrigin ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticInductionSyntax
 ArithmeticDevelopedEnclosingMissedSpine ArithmeticDevelopedEnclosingIdentitySpine ArithmeticDevelopedEnclosingApplicationPayment ArithmeticDevelopedEnclosingVariableSpine ArithmeticDevelopedEnclosingSpineReads ArithmeticDevelopedEnclosingNestedBinder
 ArithmeticDevelopedEnclosingOperandEndpoint ArithmeticDevelopedEnclosingOperandTyping ArithmeticTypedSourceTransfer ArithmeticFusedExposedCalleeRow ArithmeticSourceBinderOffsets
 ArithmeticFusedReturnGradeInduction ArithmeticSelectedStampWitness ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingVariablePayment
 ArithmeticDevelopedSignedEnclosingReturn ArithmeticDevelopedEnclosingPayment ArithmeticOriginalApplicationOccurrences ArithmeticFusedCalleeReceipt
 ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticTypedShiftLambda ArithmeticTypedEnvironment ArithmeticFusedLambdaComponents ArithmeticTermTowerBounds.
Module ArithmeticDevelopedEnclosingSpineDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation vt:=(unary TVar). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation assemble:=ArithmeticDevelopedEnclosingMissedSpine.assemble. Local Abbreviation subject:=ArithmeticDevelopedEnclosingMissedSpine.subject.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation hit Q j:=(fact(syntax_table Q)(Succ(syntax_bound Q))Natural[j;Zero]).
Local Abbreviation src:=ArithmeticSourceBinderOffsets.input. Local Abbreviation prior:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation space:=ArithmeticFusedExposedCalleeRow.space. Local Abbreviation budget:=ArithmeticDevelopedEnclosingOperandTyping.budget.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation cfg:=ArithmeticTypedSourceTransfer.models. Local Abbreviation response:=ArithmeticDevelopedEnclosingVariableSpine.response.
Local Abbreviation product:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].

(** Invert every actual application on the way back to its operator.
    Each intermediate classifier is taken from that application's typing. *)
Theorem along G O n D cells(mo:derives G(conditions O)):forall t T Z,
 derives G(typed O n D(assemble subject t cells)T)->
 (forall J f U,mv G J f->derives J(typed(rename_parameters f O)(rn f n)(rn f D)(rn f t)U)->derives J(rename_formula f Z))->derives G Z.
Proof.
 induction cells as[|x tail ih];intros t T Z whole go.
 - assert(m:mv G G(fun i=>i))by(intros A d;rewrite ArithmeticInductionSyntax.rename_identity;exact d).
   rewrite <-(ArithmeticInductionSyntax.rename_identity Z);apply(go G _ (rn(fun i=>i)T)m).
   cbn[assemble]in whole;lift m whole ArithmeticFusedCompactVariableOrigin.typed_ren.
 - eapply(ih(app t(subject x))T Z whole);intros J f C more point;rewrite ArithmeticBinaryConstructors.binary_rename in point.
   pose(mo1:=ltac:(lift more mo conditions_rename):derives J(conditions(rename_parameters f O))).
   pose(na:=ArithmeticFusedZeroHead.second J(rename_parameters f O)ArithmeticBinaryConstructors.AppNode(rn f n)(rn f t)(rn f(subject x))mo1(and_right _ _ _ point)).
   pose(nt:=ArithmeticFusedZeroHead.first J(rename_parameters f O)ArithmeticBinaryConstructors.AppNode(rn f n)(rn f t)(rn f(subject x))mo1(and_right _ _ _ point)).
   eapply(ArithmeticNormalizedApplicationOrigin.observe J(rename_parameters f O)(rn f n)(rn f D)(rn f t)(rn f(subject x))C(rename_formula f Z)mo1(and_left _ _ _ point)na).
   intros B g U C0 ca ia cb ib w h e later parts;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   apply(go B _ (pi U C0)(ArithmeticSourceStageSelection.compose _ _ _ _ _ more later));apply and_intro.
   + pose(v:=and_left _ _ _ parts);rewrite ArithmeticCapturedBetaEndpoint.model_comp in v;repeat rewrite rename_term_comp in v;exact v.
   + pose proof(later _ nt)as v;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticCapturedBetaEndpoint.model_comp in v;repeat rewrite rename_term_comp in v;exact v.
Qed.
Theorem at_input G O Q P N n D S0 z c a T ca i parent A b V raw0 e tail
 (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pn:derives G(inc P N))
 (cash:derives G(space(budget O Q)P))(old:derives G(src O n D z S0 ca i))
 (whole:derives G(typed O(Succ n)(xt D S0)(assemble subject(app(vt c)a)tail)T))
 (shape:derives G(Eq z(lam A b)))(sel:derives G(hit Q c))(kid:derives G(row Q n Zero z a raw0 e V))
 (ih:derives G(prior P N parent))(smaller:derives G(Le(Succ i)parent)):derives G(typed N n D V A).
Proof.
 eapply(along G O(Succ n)(xt D S0)tail mo(app(vt c)a)T _ whole);intros J f U more prefix;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in prefix.
 pose proof(more _ shape)as sh;cbn[rename_formula]in sh;rewrite ArithmeticBinaryConstructors.binary_rename in sh.
 pose proof(more _ cash)as room;rewrite ArithmeticFusedExposedCalleeRow.space_ren,ArithmeticDevelopedEnclosingOperandTyping.budget_ren in room.
 exact(ArithmeticDevelopedEnclosingOperandEndpoint.at_body J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f N)
   (rn f parent)(rn f n)(rn f D)(rn f S0)(rn f z)(rn f c)(rn f a)U(rn f ca)(rn f i)(rn f A)(rn f b)(rn f V)(rn f raw0)(rn f e)
   ltac:(lift more mo conditions_rename)ltac:(lift more mq conditions_rename)ltac:(lift more mp conditions_rename)
   ltac:(lift more pn ArithmeticTypedSourceTransfer.includes_rename)room ltac:(lift more old ArithmeticSourceBinderOffsets.input_ren)
   (and_left _ _ _ prefix)(and_right _ _ _ prefix)sh ltac:(lift more sel fact_rename)ltac:(lift more kid ArithmeticCapturedBinderRows.row_ren)
   ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)(more _ smaller)).
Qed.
Theorem at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A b V raw0 e tail
 (M:=obs X)(body:=assemble subject(app(vt c)a)tail)(mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (shape:derives G(Eq z(lam A b)))(raw:ArithmeticDevelopedEnclosingSpineReads.recorded G z a raw0)
 (clock:ArithmeticDevelopedEnclosingSpineReads.clocked G Q n raw0 e V)
 (limit:derives G(Le(ArithmeticTermTowerBounds.iterate 153(ArithmeticDevelopedEnclosingSpineReads.width n z a))(syntax_bound Q)))
 (ih:derives G(prior P N(o 9))):derives G(Imp(hit Q c)(typed N n D V A)).
Proof.
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body
 mm mo ko lo so inner outer prev head).
 pose(dom:=symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ binder))).
 pose(form:=and_right _ _ _ (and_right _ _ _ binder)).
 pose(argument:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(old:=ArithmeticDevelopedSignedEnclosingReturn.input_up G M O n D z(o 0)(o 2)(o 3)so argument).
 assert(actual:derives G(src O n D z ann(o 2)(o 3))).
 { pose(zt:=and_left _ _ _ old);pose(st:=and_left _ _ _ (and_right _ _ _ old)).
   apply and_intro;[apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ zt)];eqs|exact(and_right _ _ _ zt)]|
   apply and_intro;[apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ st)];eqs|
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ st)];eqs]|exact(and_right _ _ _ (and_right _ _ _ old))]]. }
 pose(src0:=and_right _ _ _ (and_right _ _ _ form)).
 pose(mark0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ outer))).
 pose(norm:=ArithmeticDevelopedEnclosingMissedSpine.head_normal G O(Succ n)tail mo(app(vt c)a)(and_right _ _ _ src0)).
 pose(na:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo norm).
 pose(kid:=ArithmeticDevelopedEnclosingSpineReads.at_clock G O M Q n z a raw0 e V mo mm mq na(and_right _ _ _ (and_left _ _ _ argument))raw clock limit).
 apply imp_intro;pose(J:=hit Q c::G).
 eapply(at_input J O Q P N n D ann z c a(o 1)(o 2)(o 3)(o 9)A b V raw0 e tail);
  [apply under;exact mo|apply under;exact mq|apply under;exact mp|apply under;exact pn|apply under;exact cash|apply under;exact actual|
   apply under;exact src0|apply under;exact shape|apply here|apply under;exact kid|apply under;exact ih|apply under;field mark0].
Qed.
(** A positive physical return is itself typed at the original annotation,
    which is therefore a product. *)
Theorem at_positive G Q R N n D c j y V A (mn:derives G(cfg N))(found:derives G(response Q R c j y V))
 (source:derives G(Imp(hit Q c)(typed N n D V A))):derives G(Imp(lambda y)(And(typed N n D y A)(product A))).
Proof.
 apply imp_intro;pose(h:=here G(lambda y));pose(p:=imp_elim _ _ _ (under _ _ _ found)h).
 pose(v:=imp_elim _ _ _ (under _ _ _ source)(and_left _ _ _ p));pose(same:=symmetry _ _ _ (and_right _ _ _ (and_right _ _ _ p))).
 assert(t:derives(lambda y::G)(typed N n D y A)).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ v)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ v)]];eqs. }
 apply and_intro;[exact t|exact(ArithmeticDevelopedEnclosingNestedBinder.at_product _ N n D y A(under _ _ _ mn)t h)].
Qed.

Theorem at_binder G Q R N n D c j y V A L t Z (mn:derives G(cfg N))(found:derives G(response Q R c j y V))
 (source:derives G(Imp(hit Q c)(typed N n D V A)))(head:derives G(Eq y(lam L t)))
 (go:forall J f H B ca ia cb ib,mv G J f->derives J(conditions H)->
 derives J(ArithmeticFusedLambdaComponents.fields H(rn f n)(rn f D)(rn f L)(rn f t)(rn f A)B ca ia cb ib)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(h:=ArithmeticTypedShiftLambda.shape_equal _ _ _ (symmetry _ _ _ head)(ArithmeticTypedEnvironment.lambda_intro G L t)).
 pose(t0:=and_left _ _ _ (imp_elim _ _ _ (at_positive G Q R N n D c j y V A mn found source)h)).
 exact(ArithmeticDevelopedEnclosingNestedBinder.at_typed G N n D y A L t Z mn t0 head go).
Qed.

Theorem at_tail G Q R N H n D z c a j y V A k tail (mn:derives G(cfg N))
 (found:derives G(response Q R c j y V))(source:derives G(Imp(hit Q c)(typed N n D V A)))(low:derives G(Not(product A)))
 (first:derives G(ArithmeticFusedCalleeReceipt.priced H k n z(app(vt c)a)y))(jobs:ArithmeticDevelopedEnclosingMissedSpine.ready G H n z tail):
 derives G(ArithmeticFusedCalleeReceipt.priced(ArithmeticDevelopedEnclosingMissedSpine.final H tail)(normal_bound(ArithmeticDevelopedEnclosingMissedSpine.final H tail))
  n z(assemble subject(app(vt c)a)tail)(assemble ArithmeticDevelopedEnclosingMissedSpine.outcome y tail)).
Proof.
 eapply(ArithmeticDevelopedEnclosingMissedSpine.from_charge G H n z(app(vt c)a)y k tail jobs first).
 apply imp_intro;pose(pos:=imp_elim _ _ _ (under _ _ _ (at_positive G Q R N n D c j y V A mn found source))(here G(lambda y))).
 exact(imp_elim _ _ _ (under _ _ _ low)(and_right _ _ _ pos)).
Qed.
(** One registered entry returns the first physical charge, its exact
    positive lookup observations, and the typing of the positive endpoint
    in the destination. The arbitrary enclosing suffix fixes the source
    of the inner application throughout. *)
Theorem at_registered G X K L O Q R H P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A j raw0 d V tail Z
 (M:=obs X)(body:=assemble subject(app(vt c)a)tail)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mr:derives G(conditions R))(mh:derives G(conditions H))
 (mp:derives G(conditions P))(pn:derives G(inc P N))(ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))
 (cost:derives G(space(budget O Q)P))(inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))(shape:derives G(Eq z(lam A(vt j))))
 (cq:derives G(ArithmeticDevelopedEnclosingIdentitySpine.room Q n z c))(cr:derives G(ArithmeticDevelopedEnclosingIdentitySpine.room R n V j))
 (cash:derives G(ArithmeticDevelopedEnclosingApplicationPayment.price H(ArithmeticDevelopedEnclosingApplicationPayment.cap Q(normal_bound R))))
 (raw:ArithmeticDevelopedEnclosingSpineReads.recorded G z a raw0)(clock:ArithmeticDevelopedEnclosingSpineReads.clocked G Q n raw0 d V)
 (limit:derives G(Le(ArithmeticTermTowerBounds.iterate 153(ArithmeticDevelopedEnclosingSpineReads.width n z a))(syntax_bound Q)))(ih:derives G(prior P N(o 9)))
 (go:forall J f y,mv G J f->derives J(ArithmeticFusedCalleeReceipt.priced(rename_parameters f H)(rn f(normal_bound H))(rn f n)(rn f z)(app(vt(rn f c))(rn f a))y)->
 derives J(response(rename_parameters f Q)(rename_parameters f R)(rn f c)(rn f j)y(rn f V))->
 derives J(Imp(lambda y)(And(typed(rename_parameters f N)(rn f n)(rn f D)y(rn f A))(product(rn f A))))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(source:=at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A(vt j)V raw0 d tail
  mm mo mq mp ko lo so pn cost inner outer prev head shape raw clock limit ih).
 eapply(ArithmeticDevelopedEnclosingVariableSpine.at_source G X K L O Q R H n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A j raw0 d V tail Z
  mm mo mq mr mh ko lo so inner outer prev head shape cq cr cash raw clock limit).
 intros J f y more paid found;apply(go J f y more paid found).
 pose proof(more _ source)as src1;cbn[rename_formula]in src1;rewrite fact_rename,ArithmeticFusedCompactVariableOrigin.typed_ren in src1.
 pose(mn:=and_left _ _ _ (and_right _ _ _ pn)).
 exact(at_positive J(rename_parameters f Q)(rename_parameters f R)(rename_parameters f N)(rn f n)(rn f D)(rn f c)(rn f j)y(rn f V)(rn f A)
  ltac:(lift more mn ArithmeticTypedSourceTransfer.models_rename)found src1).
Qed.
End ArithmeticDevelopedEnclosingSpineDomain.
Print Assumptions ArithmeticDevelopedEnclosingSpineDomain.along.
Print Assumptions ArithmeticDevelopedEnclosingSpineDomain.at_input.
Print Assumptions ArithmeticDevelopedEnclosingSpineDomain.at_site.
Print Assumptions ArithmeticDevelopedEnclosingSpineDomain.at_positive.
Print Assumptions ArithmeticDevelopedEnclosingSpineDomain.at_binder.
Print Assumptions ArithmeticDevelopedEnclosingSpineDomain.at_tail.
Print Assumptions ArithmeticDevelopedEnclosingSpineDomain.at_registered.
