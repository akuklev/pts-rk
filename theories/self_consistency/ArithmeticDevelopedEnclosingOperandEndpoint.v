(** The first enclosing argument may still reduce after its physical substitution.
    Keep the computed raw term and its read endpoint in different slots of the
    original lower row. The selected variable fixes the endpoint classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticDevelopedEnclosingReplay ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticFusedSymbolicLambdaReturn
 ArithmeticDevelopedEnclosingContinuation ArithmeticFusedFixedStandardRead ArithmeticWorkerBodyParallelProgram ArithmeticLiftedPassAgreementEffects
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedProgram
 ArithmeticFusedSelectedResultWeakening ArithmeticSelectedVariableClassifier ArithmeticDevelopedSelectedReturnTyping ArithmeticShiftCancellation
 ArithmeticFusedRetainedCalleeFormation ArithmeticFusedLambdaComponents ArithmeticFactTransport ArithmeticSourceBinderOffsets
 ArithmeticFusedZeroHead ArithmeticFusedZeroSelection ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticProjectedNormalInputs ArithmeticProjectedRawInput ArithmeticDevelopedGapPrice ArithmeticCapturedBinderRows
 ArithmeticFusedExposedCalleeRow ArithmeticFusedCalleeProductRead ArithmeticFusedCompactVariableOrigin ArithmeticFusedMarkedCallee ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedSymbolicDeclarationRead ArithmeticTypedSourceTransfer ArithmeticDevelopedLowerSortReturn ArithmeticFusedReturnGradeInduction
 ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticDevelopedPhysicalOperandPredecessor ArithmeticRankStampNodes ArithmeticDiscreteOrder
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourcePackets ArithmeticSourceSubstitutionReadbackPrice ArithmeticNormalizedApplicationOrigin
 ArithmeticDevelopedSignedEnclosingReturn ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingVariablePayment ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticBinderSkeletonCertified ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedEnclosingOperandTyping ArithmeticDevelopedEnclosingSecondOperand ArithmeticDevelopedEnclosingSiblingCall ArithmeticFusedBinderClassifierRows ArithmeticAuxiliaryTypingConstructors ArithmeticCallBounds ArithmeticDevelopedEnclosingApplicationPayment ArithmeticFusedCalleeReceipt ArithmeticCapturedBetaEndpoint ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEnclosingPayment.
Module ArithmeticDevelopedEnclosingOperandEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation vt:=(unary TVar). Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation raw Q p xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))p xs).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation room:=ArithmeticFusedSymbolicDeclarationRead.room.
Local Abbreviation seen:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation inp:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation lower:=ArithmeticCapturedLowerEntry.row. Local Abbreviation slot:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation ih0:=ArithmeticFusedReturnGradeInduction.prior. Local Abbreviation space:=ArithmeticFusedExposedCalleeRow.space.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.

Local Abbreviation at_shift:=ArithmeticDevelopedEnclosingOperandTyping.at_shift.
Local Abbreviation at_domain:=ArithmeticDevelopedEnclosingOperandTyping.at_domain.
Local Abbreviation budget:=ArithmeticDevelopedEnclosingOperandTyping.budget.
Local Abbreviation budget_ren:=ArithmeticDevelopedEnclosingOperandTyping.budget_ren.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation small:=ArithmeticFusedCalleeProductRead.bounds.
Local Abbreviation fields:=ArithmeticFusedLambdaComponents.fields.
(** The destination type of V is the sibling's actual annotation A. *)
Theorem at_reads G P N v parent n D S0 z A U a ca i cu j ca0 va V raw0 e d
 (mp:derives G(conditions P))(pn:derives G(inc P N))(cash:derives G(space v P))(bounds:small G v[n;D;z;S0;V;A;j])
 (src:derives G(inp P n D z S0 ca i))(arg:derives G(typed P(Succ n)(xt D S0)a U))
 (domain:derives G(typed P(Succ n)(xt D S0)U(srt cu)))(num:derives G(raw P Natural[cu;j]))
 (ann:derives G(seen P n D A ca0 va))(kid:derives G(row P n Zero z a raw0 e V))(cl:derives G(row P n Zero z U A d A))
 (ih:derives G(ih0 P N parent))(strict:derives G(Le(Succ i)parent)):
 derives G(And(lower P(slot n D z S0 U V A ca i cu j)a raw0 e A d)(typed N n D V A)).
Proof.
 pose(s:=slot n D z S0 U V A ca i cu j).
 assert(ent:derives G(ArithmeticFusedMarkedCallee.inputs P s a raw0 e A d)).
 { apply and_intro;[exact src|apply and_intro;[exact arg|apply and_intro;[exact domain|apply and_intro;[exact num|apply and_intro;assumption]]]]. }
 pose(line:=ArithmeticFusedExposedCalleeRow.from_sorted_using G P v s a raw0 e A d ca0 va parent mp cash bounds ent ann
   (ArithmeticDevelopedLowerSortReturn.ByReturn N pn ih)strict).
 assert(nv:derives G(nf P n V))by(unfold lower,ArithmeticCapturedLowerEntry.row in line;field line).
 apply and_intro;[exact line|apply and_intro;[exact(ArithmeticFusedReturnGradeInduction.lower G P N parent s a raw0 e A d ih strict line)|
 exact(ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal _ pn nv)]].
Qed.

Theorem at_fields G O Q P N parent n D S0 z c a T U H ca i cu j cv jv x h script A b B ca0 va cb0 vb V raw0 e
 (v:=budget O Q)(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (pn:derives G(inc P N))(cash:derives G(space v P))(src:derives G(inp O n D z S0 ca i))
 (original:derives G(parts O(Succ n)(xt D S0)(vt c)a T U H cu j cv jv x h script))
 (normal:derives G(nf O(Succ n)a))(shape:derives G(Eq z(lam A b)))(decl:derives G(fields O n D A b S0 B ca0 va cb0 vb))
 (hit:derives G(raw Q Natural[c;Zero]))(kid:derives G(row Q n Zero z a raw0 e V))
 (ih:derives G(ih0 P N parent))(strict:derives G(Le(Succ i)parent)):derives G(typed N n D V A).
Proof.
 pose(top:=ArithmeticTermTowerBounds.increasing 640 G v).
 assert(ss:derives G(Le v(syntax_bound P)))by(exact(transitive _ _ _ _ top(and_left _ _ _ cash))).
 assert(sn:derives G(Le v(normal_bound P)))by(exact(transitive _ _ _ _ top(and_right _ _ _ cash))).
 assert(ro:derives G(Le(room O)v))by(unfold v,budget;ArithmeticFusedZeroSelection.pick).
 assert(no:derives G(Le(normal_bound O)v))by(eapply transitive;[|exact ro];unfold room;ArithmeticFusedZeroSelection.pick).
 assert(so:derives G(Le(syntax_bound O)v))by(eapply transitive;[|exact ro];unfold room;ArithmeticFusedZeroSelection.pick).
 assert(nq:derives G(Le(normal_bound Q)v))by(unfold v,budget;ArithmeticFusedZeroSelection.pick).
 assert(cov:derives G(ArithmeticFusedMarkedCallerReturn.covers P O))by(apply and_intro;[exact(transitive _ _ _ _ ro ss)|exact(transitive _ _ _ _ ro sn)]).
 pose(op:=ArithmeticFusedMarkedCallerReturn.include_source G O P mo mp cov).
 assert(qp:derives G(inc Q P)).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mq)|apply and_intro;[exact(ArithmeticTypedSourceTransfer.joint _ _ mp)|apply and_intro]].
   - eapply transitive;[|exact ss];unfold v,budget;ArithmeticFusedZeroSelection.pick.
   - exact(transitive _ _ _ _ nq sn). }
 pose(arg:=and_left _ _ _ (and_right _ _ _ original)).
 pose(cod:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ original))).
 pose(nu:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G O P(Succ n)(xt D S0)a U mo mp(and_left _ _ _ cov)(and_right _ _ _ cov)arg).
 pose(zty:=and_left _ _ _ (and_left _ _ _ src));pose(nz:=and_right _ _ _ (and_left _ _ _ src)).
 assert(zl:derives G(nf O n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact nz];eqs).
 pose(na:=ArithmeticFusedZeroHead.first G O ArithmeticBinaryConstructors.LamNode n A b mo zl).
 pose(sh:=and_left _ _ _ (at_shift G O Q n D S0 c A B U H mo mq hit(and_left _ _ _ original)(and_left _ _ _ decl))).
 pose(bd:=fun t (q:derives G(Le t(normal_bound O)))=>transitive _ _ _ _ q no).
 pose(vis:=ArithmeticRankStampNodes.visible G O n D z S0).
 pose(dn:=bd n(vis 0 zty));pose(dz:=bd z(vis 2 zty));pose(du:=bd U(ArithmeticRankStampNodes.visible G O _ _ _ _ 3 arg)).
 assert(cut:derives G(Le(it 306 v)(it 640 v)))by(apply ArithmeticTermTowerBounds.height_monotone;lia).
 pose(sx:=ArithmeticDevelopedSignedEnclosingReturn.input_up G O P n D z S0 ca i op src).
 assert(ap:derives G(typed P(Succ n)(xt D S0)a U)).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary G O P ArithmeticNormalizedProgram.Typing _ op arg)|
  exact(ArithmeticTypedSourceTransfer.auxiliary G O P ArithmeticNormalizedProgram.Normal _ op normal)]. }
 assert(up:derives G(typed P(Succ n)(xt D S0)U(srt cu))).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary G O P ArithmeticNormalizedProgram.Typing _ op cod)|exact nu]. }
 assert(num:derives G(raw O Natural[cu;j]))by(field original).
 pose(np:=ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ op num).
 assert(ann:derives G(seen P n D A ca0 va)).
 { apply and_intro;[eapply(ArithmeticTypedSourceTransfer.auxiliary G O P ArithmeticNormalizedProgram.Typing _ op);field decl|
 eapply(ArithmeticTypedSourceTransfer.numeric G O P Natural _ op);field decl]. }
 pose(br:=ArithmeticDevelopedPhysicalOperandPredecessor.copy G Q P n z a raw0 e V qp kid).
 assert(limits:small G v[n;D;z;S0;V;A;j]).
 { intros [|[|[|[|[|[|[|u]]]]]]];cbn[nth];[exact dn|exact(bd D(vis 1 zty))|exact dz|exact(bd S0(vis 3 zty))|
   exact(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3(and_right _ _ _ kid))nq)|
   exact(bd A(ArithmeticRankStampNodes.visible G O n D A(srt ca0)2(and_left _ _ _ (and_right _ _ _ decl))))|
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound G _ _ Natural[cu;j]1 num)|exact so]|destruct u;apply zero]. }
 eapply(at_domain G O P v n z A U _ mo mp nz na nu sh dn dz du(transitive _ _ _ _ cut(and_left _ _ _ cash))(transitive _ _ _ _ cut(and_right _ _ _ cash))).
 intros J f d more cl;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 pose(bounds:=ArithmeticFusedCalleeProductRead.move_bounds _ _ _ _ _ more limits).
 pose proof(more _ ap)as ap1;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename in ap1.
 pose proof(more _ up)as up1;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in up1.
 exact(and_right _ _ _ (at_reads J(rename_parameters f P)(rename_parameters f N)(rn f v)(rn f parent)(rn f n)(rn f D)(rn f S0)(rn f z)(rn f A)(rn f U)(rn f a)
  (rn f ca)(rn f i)(rn f cu)(rn f j)(rn f ca0)(rn f va)(rn f V)(rn f raw0)(rn f e)d
  ltac:(lift more mp conditions_rename)ltac:(lift more pn ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more cash ArithmeticFusedExposedCalleeRow.space_ren)bounds
  ltac:(lift more sx ArithmeticSourceBinderOffsets.input_ren)ap1 up1 ltac:(lift more np fact_rename)ltac:(lift more ann ArithmeticWorkerBodyLabelledLambda.sorted_rename)
  ltac:(lift more br ArithmeticCapturedBinderRows.row_ren)cl ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)(more _ strict))).
Qed.
Local Lemma at_rule G O Q P N parent n D S0 z c a T U H ca i cu j cv jv x h script A b V raw0 e
 (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))(src:derives G(inp O n D z S0 ca i))
 (original:derives G(parts O(Succ n)(xt D S0)(vt c)a T U H cu j cv jv x h script))
 (normal:derives G(nf O(Succ n)a))(shape:derives G(Eq z(lam A b)))(hit:derives G(raw Q Natural[c;Zero]))
 (kid:derives G(row Q n Zero z a raw0 e V))(ih:derives G(ih0 P N parent))(strict:derives G(Le(Succ i)parent)):derives G(typed N n D V A).
Proof.
 pose(z0:=and_left _ _ _ src).
 assert(zty:derives G(ty O n D(lam A b)S0))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ z0)];eqs).
 assert(nz:derives G(nf O n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ z0)];eqs).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 5(normal_bound O));[|exact(ArithmeticFusedLambdaComponents.expose G O n D A b S0 mo zty nz)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 match goal with |-derives (?Y::?L) _=>pose(f:=fun j=>5+j);pose(J:=Y::L);pose(more:=ArithmeticSourceModelWitnesses.under_block 5 G(normal_bound O)Y);pose(decl:=here L Y)end.
 pose proof(more _ original)as old;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in old.
 pose proof(more _ shape)as literal;cbn[rename_formula]in literal;rewrite ArithmeticBinaryConstructors.binary_rename in literal.
 eapply(at_fields J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f N)
 (rn f parent)(rn f n)(rn f D)(rn f S0)(rn f z)(rn f c)(rn f a)(rn f T)(rn f U)(rn f H)(rn f ca)(rn f i)(rn f cu)(rn f j)(rn f cv)(rn f jv)
 (rn f x)(rn f h)(rn f script)(rn f A)(rn f b)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)(rn f V)(rn f raw0)(rn f e));
 [lift more mo conditions_rename|lift more mq conditions_rename|lift more mp conditions_rename|lift more pn ArithmeticTypedSourceTransfer.includes_rename|
  pose proof(more _ cash)as v;rewrite ArithmeticFusedExposedCalleeRow.space_ren,budget_ren in v;exact v|
  lift more src ArithmeticSourceBinderOffsets.input_ren|exact old|lift more normal ArithmeticHereditaryNormalSyntax.normal_rename|exact literal|exact decl|
  lift more hit fact_rename|lift more kid ArithmeticCapturedBinderRows.row_ren|lift more ih ArithmeticFusedReturnGradeInduction.prior_ren|exact(more _ strict)].
Qed.

Theorem at_body G O Q P N parent n D S0 z c a T ca i A b V raw0 e
 (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pn:derives G(inc P N))
 (cash:derives G(space(budget O Q)P))(src:derives G(inp O n D z S0 ca i))
 (typed0:derives G(ty O(Succ n)(xt D S0)(app(vt c)a)T))(nf0:derives G(nf O(Succ n)(app(vt c)a)))
 (shape:derives G(Eq z(lam A b)))(hit:derives G(raw Q Natural[c;Zero]))(kid:derives G(row Q n Zero z a raw0 e V))
 (ih:derives G(ih0 P N parent))(strict:derives G(Le(Succ i)parent)):derives G(typed N n D V A).
Proof.
 pose(na:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo nf0).
 eapply(ArithmeticNormalizedApplicationOrigin.observe G O(Succ n)(xt D S0)(vt c)a T _ mo typed0 na).
 intros J f U H cu j cv jv x h script more old;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in old.
 pose proof(more _ shape)as literal;cbn[rename_formula]in literal;rewrite ArithmeticBinaryConstructors.binary_rename in literal.
 eapply(at_rule J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f N)
  (rn f parent)(rn f n)(rn f D)(rn f S0)(rn f z)(rn f c)(rn f a)(rn f T)U H(rn f ca)(rn f i)cu j cv jv x h script(rn f A)(rn f b)(rn f V)(rn f raw0)(rn f e));
 [lift more mo conditions_rename|lift more mq conditions_rename|lift more mp conditions_rename|lift more pn ArithmeticTypedSourceTransfer.includes_rename|
  pose proof(more _ cash)as v;rewrite ArithmeticFusedExposedCalleeRow.space_ren,budget_ren in v;exact v|
  lift more src ArithmeticSourceBinderOffsets.input_ren|exact old|lift more na ArithmeticHereditaryNormalSyntax.normal_rename|exact literal|
  lift more hit fact_rename|lift more kid ArithmeticCapturedBinderRows.row_ren|lift more ih ArithmeticFusedReturnGradeInduction.prior_ren|exact(more _ strict)].
Qed.

Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned.
(** Both application registrations and the preceding return determine the
    sibling input, the source of the binder body and the strict bound used
    by the return induction.  No typing of V is supplied. *)
Theorem at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A b V raw0 e
 (M:=obs X)(body:=app(vt c)a)(mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (shape:derives G(Eq z(lam A b)))(hit:derives G(raw Q Natural[c;Zero]))(kid:derives G(row Q n Zero z a raw0 e V))
 (ih:derives G(ih0 P N(o 9))):derives G(typed N n D V A).
Proof.
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body
 mm mo ko lo so inner outer prev head).
 pose(dom:=symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ binder))).
 pose(form:=and_right _ _ _ (and_right _ _ _ binder)).
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(old:=ArithmeticDevelopedSignedEnclosingReturn.input_up G M O n D z(o 0)(o 2)(o 3)so src).
 assert(actual:derives G(inp O n D z ann(o 2)(o 3))).
 { pose(zt:=and_left _ _ _ old);pose(st:=and_left _ _ _ (and_right _ _ _ old)).
   apply and_intro;[apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ zt)];eqs|exact(and_right _ _ _ zt)]|
   apply and_intro;[apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ st)];eqs|
   eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ st)];eqs]|exact(and_right _ _ _ (and_right _ _ _ old))]]. }
 pose(src0:=and_right _ _ _ (and_right _ _ _ form)).
 pose(mark0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ outer))).
 exact(at_body G O Q P N(o 9)n D ann z c a(o 1)(o 2)(o 3)A b V raw0 e mo mq mp pn cash actual
   (and_left _ _ _ src0)(and_right _ _ _ src0)shape hit kid ih ltac:(field mark0)).
Qed.
Local Abbreviation fund:=ArithmeticDevelopedEnclosingSiblingCall.funding.
Local Abbreviation capacity:=ArithmeticDevelopedEnclosingSecondOperand.capacity.
Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation product:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Abbreviation booking:=ArithmeticDevelopedEnclosingApplicationPayment.booking.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Lemma ret_ren K L n D x C r a b i j g w h y f:rename_formula f(ret K L n D x C r a b i j g w h y)=
 ret(rename_parameters f K)(rename_parameters f L)(rn f n)(rn f D)(rn f x)(rn f C)(rr f r)(rn f a)(rn f b)(rn f i)(rn f j)(rn f g)(rn f w)(rn f h)(rn f y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.
Local Abbreviation base:=ArithmeticDevelopedEnclosingVariablePayment.base.

(** Only the selected variable needs a diagonal row. The right subtree may
    contain applications and its raw substitution may take more steps. *)
Lemma at_variable G O M Q n z c a W (v:=base n z c a)
 (mo:derives G(conditions O))(mm:derives G(conditions M))(mq:derives G(conditions Q))
 (body:derives G(nf O(Succ n)(app(vt c)a)))(nz:derives G(nf M n z))
 (sy:derives G(Le(it 306 v)(syntax_bound Q)))(au:derives G(Le(it 306 v)(normal_bound Q)))
 (go:forall J f F d,mv G J f->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(vt(rn f c))F d F)->derives J(rename_formula f W)):derives G W.
Proof.
 pose(nc:=ArithmeticFusedZeroHead.first G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo body).
 pose(vc:=ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal[Succ n;vt c]1 nc).
 assert(tree:derives G(pure(normal_bound O)(vt c)))by(eapply (ArithmeticBinderSkeletonCertified.leaf G(normal_bound O)true c);
 eapply transitive;[exact vc|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]).
 eapply(ArithmeticFusedBinderClassifierRows.fixed G Q O M(normal_bound O)v n Zero z(vt c)W mq mo mm nz nc vc tree(zero _ _)).
 - unfold v,base;ArithmeticFusedZeroSelection.pick.
 - unfold v,base;ArithmeticFusedZeroSelection.pick.
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|unfold v,base;ArithmeticFusedZeroSelection.pick].
 - exact sy.
 - exact au.
 - intros J f F d more left;apply(go J f F d more);rewrite ArithmeticArgumentPruning.unary_rename in left;exact left.
Qed.

Local Lemma endpoint_bound G H k n z t y (paid:derives G(ArithmeticFusedCalleeReceipt.priced H k n z t y)):
 derives G(Le y(normal_bound H)).
Proof.
 eapply(ArithmeticFusedCalleeReceipt.open_pair G H k n z t y _ paid);intros J f raw0 d more _ _ pair.
 exact(ArithmeticSourceSubstitutionReadbackPrice.read_field J(rename_parameters f H)(rn f n)raw0 d(rn f y)3(and_right _ _ _ pair)).
Qed.

Section Enclosing.
Context {G X K L O Q P N Q2 P2 N2 R2 R n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A i u L0 K0 raw0 e V}
 (M:=obs X)(body:=app(vt c)a)(sib:=app(vt i)u)
 (mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (mq2:derives G(conditions Q2))(mp2:derives G(conditions P2))(mr2:derives G(conditions R2))(mr:derives G(conditions R))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(pn2:derives G(inc P2 N2))
 (cash:derives G(space(budget O Q)P))(cash2:derives G(space(capacity M N Q2)P2))(enough:derives G(fund Q2 R2 R n(normal_bound Q)i u))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (zs:derives G(Eq z(lam A sib)))(tree:derives G(pure(normal_bound M)u))(prod0:derives G(Eq A(pi L0 K0)))(terminal:derives G(Not(product L0)))
 (ih:derives G(ih0 P N(o 9)))(next:derives G(ih0 P2 N2(o 3)))(right:derives G(row Q n Zero z a raw0 e V)).

(** Identify the lambda chosen by the actual variable substitution, then use
    the two original ordered inductions to pay its body at the read endpoint. *)
Theorem at_booking J f F d (move:mv G J f)(left:derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(vt(rn f c))F d F)):
 booking J(rename_parameters f R)(rn f n)(rn f V)F.
Proof.
 intros B g A1 t W later literal go.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ move later);pose(fg:=fun j=>g(f j)).
 pose proof(later _ left)as left0;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticArgumentPruning.unary_rename in left0;repeat rewrite rename_term_comp in left0.
 pose(hit:=ArithmeticDevelopedEnclosingVariablePayment.selected B(rename_parameters fg Q)(rn fg n)(rn fg z)(rn fg c)(rn g F)(rn g d)A1 t ltac:(lift both mq conditions_rename)left0 literal).
 pose proof(both _ zs)as real;unfold sib in real;cbn[rename_formula]in real;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in real.
 pose(eq:=transitivity _ _ _ _ (symmetry _ _ _ real)(and_right _ _ _ hit)).
 pose proof(both _ outer)as out;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in out.
 pose proof(both _ head)as h;unfold body in h;cbn[rename_formula]in h;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in h.
 pose proof(both _ cash)as cover;rewrite ArithmeticFusedExposedCalleeRow.space_ren,budget_ren in cover.
 pose(ty0:=at_site B(ArithmeticSelectedStampWitness.ren fg X)(rename_parameters fg K)(rename_parameters fg L)(rename_parameters fg O)(rename_parameters fg Q)(rename_parameters fg P)(rename_parameters fg N)
 (rn fg n)(rn fg D)(rn fg fn)(rn fg x)(rn fg z)(rn fg C)(rn fg T)(rr fg r)(rr fg o)
 (rn fg a0)(rn fg b0)(rn fg i0)(rn fg j0)(rn fg g0)(rn fg w0)(rn fg h0)(rn fg endpoint)(rn fg ann)(rn fg c)(rn fg a)(rn fg A)(app(vt(rn fg i))(rn fg u))(rn fg V)(rn fg raw0)(rn fg e)
 ltac:(lift both mm conditions_rename)ltac:(lift both mo conditions_rename)ltac:(lift both mq conditions_rename)ltac:(lift both mp conditions_rename)
 ltac:(lift both ko ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both lo ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift both so ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift both pn ArithmeticTypedSourceTransfer.includes_rename)cover ltac:(lift both inner ArithmeticOriginalApplicationOccurrences.origin_ren)out
 ltac:(lift both prev ret_ren)h real(and_left _ _ _ hit)ltac:(lift both right ArithmeticCapturedBinderRows.row_ren)ltac:(lift both ih ArithmeticFusedReturnGradeInduction.prior_ren)).
 pose(original:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose proof(both _ cash2)as morecash;rewrite ArithmeticFusedExposedCalleeRow.space_ren,ArithmeticDevelopedEnclosingSecondOperand.capacity_ren in morecash.
 assert(buy:ArithmeticDevelopedEnclosingVariablePayment.purchase B(rename_parameters fg R)(rn fg n)(rn fg V)t).
 {eapply ArithmeticDevelopedEnclosingSiblingCall.at_equal;[exact(ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq)|].
  eapply(ArithmeticDevelopedEnclosingSecondOperand.at_paid B(rename_parameters fg M)(rename_parameters fg N)(rename_parameters fg Q)(rename_parameters fg Q2)
  (rename_parameters fg P2)(rename_parameters fg N2)(rename_parameters fg R2)(rename_parameters fg R)(rn fg n)(rn fg D)(rn fg z)(rn fg(o 0))(rn fg(o 2))(rn fg(o 3))
  (rn fg A)(rn fg V)(rn fg i)(rn fg u)(rn fg L0)(rn fg K0)(rn fg raw0)(rn fg e)
  ltac:(lift both mm conditions_rename)ltac:(lift both (and_left _ _ _ (and_right _ _ _ pn)) ArithmeticTypedSourceTransfer.models_rename)ltac:(lift both mq conditions_rename)
  ltac:(lift both mq2 conditions_rename)ltac:(lift both mp2 conditions_rename)ltac:(lift both mr2 conditions_rename)ltac:(lift both mr conditions_rename)
  ltac:(lift both pn2 ArithmeticTypedSourceTransfer.includes_rename)morecash ltac:(lift both enough ArithmeticDevelopedEnclosingSiblingCall.funding_ren)
  ltac:(lift both original ArithmeticSourceBinderOffsets.input_ren)real ty0 ltac:(lift both (and_right _ _ _ right) ArithmeticTypedSourcePackets.read_rename)
  ltac:(lift both tree ArithmeticBinderSkeletonCertified.pure_rename)ltac:(lift both next ArithmeticFusedReturnGradeInduction.prior_ren)).
  - pose proof(both _ prod0)as e0;cbn[rename_formula]in e0;rewrite ArithmeticBinaryConstructors.binary_rename in e0;exact e0.
  - pose proof(both _ terminal)as h0';cbn[Not rename_formula]in h0';rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in h0';exact h0'. }
 eapply(buy W);intros E k y ext paid;apply(go E k y ext).
 rewrite !ArithmeticCapturedBetaEndpoint.model_comp;repeat rewrite rename_term_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in paid;repeat rewrite rename_term_comp in paid.
 change (normal_bound(rename_parameters fg R))with(rn fg(normal_bound R))in paid;rewrite rename_term_comp in paid.
 change (normal_bound(rename_parameters f R))with(rn f(normal_bound R));rewrite rename_term_comp;exact paid.
Qed.
(** Return the first enclosing application against its own registered parent.
    The only supplied child row is the possibly reducing right operand. *)
Theorem at_parent H S Z (v:=ArithmeticDevelopedEnclosingApplicationPayment.cap Q(normal_bound R))
 (mh:derives G(conditions H))(ho:derives G(inc H O))(cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price H O))
 (room:derives G(ArithmeticDevelopedEnclosingApplicationPayment.price H v))(parent_ih:derives G(ih0 O S(o 9)))
 (sy:derives G(Le(it 306(base n z c a))(syntax_bound Q)))(au:derives G(Le(it 306(base n z c a))(normal_bound Q)))
 (go:forall J f y w d,mv G J f->derives J(ArithmeticFusedCalleeReceipt.priced(rename_parameters f H)(it 2202(rn f v))(rn f n)(rn f z)(rn f body)y)->
 derives J(ret(rename_parameters f O)(rename_parameters f S)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
  (rn f ann)(rn f body)(rn f(o 3))(rn f(o 5))(rn f(o 9))w d y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body
  mm mo ko lo so inner outer prev head).
 pose(sub:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ binder)))).
 pose(original:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 eapply(at_variable G O M Q n z c a Z mo mm mq (and_right _ _ _ sub)(and_right _ _ _ (and_left _ _ _ original))sy au).
 intros J f F d m left.
 pose proof(m _ outer)as out;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in out.
 pose proof(m _ head)as h;cbn[rename_formula]in h;rewrite ArithmeticBinaryConstructors.binary_rename in h.
 pose proof(m _ room)as room1;unfold ArithmeticDevelopedEnclosingApplicationPayment.price in room1;rewrite ArithmeticDevelopedEnclosingReplay.price_ren in room1;unfold v in room1;rewrite ArithmeticDevelopedEnclosingApplicationPayment.cap_ren in room1.
 eapply(ArithmeticDevelopedEnclosingApplicationPayment.at_parent J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f K)(rename_parameters f L)(rename_parameters f O)
 (rename_parameters f S)(rename_parameters f Q)(rename_parameters f R)(rename_parameters f H)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f z)(rn f C)(rn f T)
 (rr f r)(rr f o)(rn f a0)(rn f b0)(rn f i0)(rn f j0)(rn f g0)(rn f w0)(rn f h0)(rn f endpoint)(rn f ann)(rn f body)(vt(rn f c))(rn f a)F d F(rn f raw0)(rn f e)(rn f V)(rename_formula f Z)
 ltac:(lift m mm conditions_rename)ltac:(lift m mo conditions_rename)ltac:(lift m mq conditions_rename)ltac:(lift m mr conditions_rename)ltac:(lift m mh conditions_rename)
 ltac:(lift m ko ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m lo ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m so ArithmeticTypedSourceTransfer.includes_rename)
 ltac:(lift m ho ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift m cost ArithmeticFusedSymbolicLambdaReturn.price_ren)room1
 ltac:(lift m inner ArithmeticOriginalApplicationOccurrences.origin_ren)out ltac:(lift m prev ret_ren)h ltac:(unfold body;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;apply eq_reflexivity)left
 ltac:(lift m right ArithmeticCapturedBinderRows.row_ren)(at_booking J f F d m left)ltac:(lift m parent_ih ArithmeticFusedReturnGradeInduction.prior_ren)).
 - intros B g y w k more paid returned;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
   eapply(go B _ y w k both).
   + rewrite ArithmeticCapturedBetaEndpoint.model_comp in paid;repeat rewrite rename_term_comp in paid.
     unfold v;change (normal_bound(rename_parameters f R))with(rn f(normal_bound R))in paid;rewrite <-(ArithmeticDevelopedEnclosingApplicationPayment.cap_ren Q(normal_bound R)f)in paid;rewrite rename_term_comp in paid;exact paid.
   + rewrite !ArithmeticCapturedBetaEndpoint.model_comp in returned;unfold ret,ArithmeticSuperdevelopmentSubstitutionInduction.ren in returned|-*;repeat rewrite rename_term_comp in returned;exact returned.
Qed.
(** Replay the stored enclosing frame, with its original marked sibling,
    after paying the possibly reducing body argument in the separate checker. *)
Theorem at_kept H S F U q s child mark phys mark1 whole mark2 l Z
 (v:=ArithmeticDevelopedEnclosingApplicationPayment.cap Q(normal_bound R))
 (total:=ArithmeticDevelopedEnclosingReplay.budget n whole ann body z l(o 8)(normal_bound H)(normal_bound H))
 (mh:derives G(conditions H))(ho:derives G(inc H O))(cost:derives G(ArithmeticFusedSymbolicLambdaReturn.price H O))
 (room:derives G(ArithmeticDevelopedEnclosingApplicationPayment.price H v))(parent_ih:derives G(ih0 O S(o 9)))
 (sy:derives G(Le(it 306(base n z c a))(syntax_bound Q)))(au:derives G(Le(it 306(base n z c a))(normal_bound Q)))
 (mf:derives G(conditions F))(mu:derives G(conditions U))(funded:derives G(ArithmeticDevelopedEnclosingContinuation.price U total))
 (valid:derives G(ArithmeticLiftedPassAgreementEffects.valid q))
 (frame:ArithmeticDevelopedSignedEnclosingReturn.placement G q(Some ArithmeticWorkerBodyParallelProgram.ApplicationHead)s n child mark z(o 12)phys mark1 whole mark2)
 (left:derives G(ArithmeticFusedFixedStandardRead.receipt F l n phys endpoint))
 (go:forall J f y w d,mv G J f->derives J(ArithmeticFusedFixedStandardRead.receipt(rename_parameters f U)(it 2202(rn f total))(rn f n)(rn f whole)y)->
 derives J(ret(rename_parameters f O)(rename_parameters f S)(rn f n)(rn f D)(rn f z)(rn f T)(rr f o)
  (rn f ann)(rn f body)(rn f(o 3))(rn f(o 5))(rn f(o 9))w d y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(sibling:=ArithmeticDevelopedEnclosingPayment.original_argument G X q n D(app fn x)z T o(s 8)(s 10)mm outer valid
  (ArithmeticDevelopedSignedEnclosingReturn.sibling_row _ _ _ _ _ _ _ _ _ _ _ _ _ frame)).
 pose(fe:=ArithmeticDevelopedSignedEnclosingReturn.same_function _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 pose(pe:=ArithmeticDevelopedSignedEnclosingReturn.parent_value _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
 assert(stored:derives G(Eq(app phys(s 8))whole))by(eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[exact fe|apply eq_reflexivity]|exact pe]).
 eapply(at_parent H S Z mh ho cost room parent_ih sy au).
 intros J f y w d more sub settled;apply(go J f y w d more);[|exact settled].
 pose proof(more _ head)as eh;cbn[rename_formula]in eh;rewrite ArithmeticBinaryConstructors.binary_rename in eh.
 pose proof(more _ stored)as ew;cbn[rename_formula]in ew;rewrite ArithmeticBinaryConstructors.binary_rename in ew.
 unfold total;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren.
 eapply(ArithmeticDevelopedEnclosingContinuation.at_booked J(rename_parameters f F)(rename_parameters f M)(rename_parameters f H)(rename_parameters f U)
  (rn f n)(rn f phys)(rn f(s 8))(rn f whole)(rn f endpoint)(rn f ann)(rn f body)(rn f z)(rn f l)(rn f(o 8))(it 2202(rn f v))y(normal_bound(rename_parameters f H))
  ltac:(lift more mf conditions_rename)ltac:(lift more mm conditions_rename)ltac:(lift more mh conditions_rename)ltac:(lift more mu conditions_rename)).
 - pose proof(more _ funded)as pay;rewrite ArithmeticDevelopedEnclosingContinuation.price_ren in pay;unfold total in pay;rewrite ArithmeticDevelopedEnclosingContinuation.budget_ren in pay;exact pay.
 - lift more left ArithmeticFusedFixedStandardRead.receipt_ren.
 - exact eh.
 - lift more sibling ArithmeticTypedSourcePackets.read_rename.
 - exact ew.
 - exact sub.
 - pose proof(more _ (and_right _ _ _ room))as lim;cbn[rename_formula]in lim;rewrite ArithmeticTermTowerBounds.iterate_rename in lim;exact lim.
 - eapply endpoint_bound;exact sub.
Qed.
End Enclosing.
End ArithmeticDevelopedEnclosingOperandEndpoint.
Print Assumptions ArithmeticDevelopedEnclosingOperandEndpoint.at_reads.
Print Assumptions ArithmeticDevelopedEnclosingOperandEndpoint.at_fields.
Print Assumptions ArithmeticDevelopedEnclosingOperandEndpoint.at_body.
Print Assumptions ArithmeticDevelopedEnclosingOperandEndpoint.at_site.
Print Assumptions ArithmeticDevelopedEnclosingOperandEndpoint.at_booking.
Print Assumptions ArithmeticDevelopedEnclosingOperandEndpoint.at_parent.
Print Assumptions ArithmeticDevelopedEnclosingOperandEndpoint.at_kept.
