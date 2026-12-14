(** Type the computed argument of an enclosing variable call at the literal
    annotation of the selected sibling.  The selected variable's classifier
    is a weakening; ordinary substitution cancels its domain shift.  The
    existing strict return induction can then type the argument read. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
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
 ArithmeticQuantifierBlocks ArithmeticBinderSkeletonCertified ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticCapturedBetaEndpoint ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticDevelopedEnclosingPayment.
Module ArithmeticDevelopedEnclosingOperandTyping.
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

Theorem at_shift G O Q n D S0 c A B U H (mo:derives G(conditions O))(mq:derives G(conditions Q))
 (hit:derives G(raw Q Natural[c;Zero]))(head:derives G(ty O(Succ n)(xt D S0)(vt c)(pi U H)))
 (product:derives G(Eq S0(pi A B))):derives G(And(raw O Shift[Zero;A;U])(raw O Shift[Succ Zero;B;H])).
Proof.
 pose(num:=ArithmeticDevelopedSelectedReturnTyping.typed_index G O(syntax_bound Q)(syntax_table Q)(Succ n)(xt D S0)c(pi U H)Zero mo(original_model _ _ mq)hit head).
 pose(sh:=ArithmeticSelectedVariableClassifier.variable_shift G O n D S0 c(pi U H)mo num head).
 eapply ArithmeticFusedSelectedResultWeakening.pieces;[exact(original_model _ _ mo)|].
 eapply ArithmeticFactTransport.transport;[|exact sh];eqs.
Qed.

(** Produce the classifier read directly in the chosen payer. *)
Theorem at_domain G O P v n z A U Z (mo:derives G(conditions O))(mp:derives G(conditions P))
 (nz:derives G(nf O n z))(na:derives G(nf O n A))(nu:derives G(nf P(Succ n)U))(sh:derives G(raw O Shift[Zero;A;U]))
 (dn:derives G(Le n v))(dz:derives G(Le z v))(du:derives G(Le U v))
 (bs:derives G(Le(it 306 v)(syntax_bound P)))(bn:derives G(Le(it 306 v)(normal_bound P)))
 (go:forall J f d,mv G J f->derives J(row(rename_parameters f P)(rn f n)Zero(rn f z)(rn f U)(rn f A)d(rn f A))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticProjectedNormalInputs.with_inputs G P O n z U Z(ArithmeticTypedSourceTransfer.joint _ _ mp)(ArithmeticTypedSourceTransfer.joint _ _ mo)nu nz).
 intros J f more sz su.
 eapply(ArithmeticProjectedRawInput.observe J(rn f v)(rn f n)Zero(rn f z)(rn f U)(rename_formula f Z)sz su(zero _ _)(more _ dn)(more _ dz)(more _ du)).
 intros L g y later value;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in value.
 pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more later);pose(fg:=fun i=>g(f i)).
 pose(W:=it 153(rn fg v));pose(R:=ArithmeticProjectedRawInput.table _ _ _ _ _ _ _ value).
 pose(eq:=ArithmeticShiftCancellation.cross_model L _ _ W R Zero(rn fg z)(rn fg A)(rn fg U)y
   ltac:(lift both (original_model _ _ mo) model_rename)(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ value)
   ltac:(lift both sh fact_rename)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ value)).
 assert(norm:derives L(nf(rename_parameters fg O)(rn fg n)y)).
 { eapply ArithmeticFactTransport.transport;[|lift both na ArithmeticHereditaryNormalSyntax.normal_rename];repeat first[split|apply eq_reflexivity|apply symmetry;exact eq|exact tt]. }
 eapply(ArithmeticDevelopedGapPrice.fixed L(rename_parameters fg P)(rename_parameters fg O)(rn fg v)(rn fg n)Zero(rn fg z)(rn fg U)y _
  ltac:(lift both mp conditions_rename)ltac:(lift both mo conditions_rename)norm).
 - pose proof(both _ bs)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - pose proof(both _ bn)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - exact(both _ dn).
 - exact value.
 - intros K h d next obj;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   pose(all0:=ArithmeticSourceStageSelection.compose _ _ _ _ _ both next).
   rewrite ArithmeticCapturedBetaEndpoint.model_comp in obj;repeat rewrite rename_term_comp in obj.
   pose proof(next _ eq)as same;cbn[rename_formula]in same;rewrite rename_term_comp in same.
   eapply(go K _ d all0);apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ obj)| |exact(and_right _ _ _ obj)];eqs.
Qed.
Definition budget O Q:=sum[room O;syntax_bound Q;normal_bound Q].
Lemma budget_ren O Q f:rn f(budget O Q)=budget(rename_parameters f O)(rename_parameters f Q).
Proof. unfold budget,sum;cbn[fold_right rename_term];rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren;reflexivity. Qed.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation small:=ArithmeticFusedCalleeProductRead.bounds.
Local Abbreviation fields:=ArithmeticFusedLambdaComponents.fields.
(** The destination type of V is the sibling's actual annotation A. *)
Theorem at_reads G P N v parent n D S0 z A U a ca i cu j ca0 va V e d
 (mp:derives G(conditions P))(pn:derives G(inc P N))(cash:derives G(space v P))(bounds:small G v[n;D;z;S0;V;A;j])
 (src:derives G(inp P n D z S0 ca i))(arg:derives G(typed P(Succ n)(xt D S0)a U))
 (domain:derives G(typed P(Succ n)(xt D S0)U(srt cu)))(num:derives G(raw P Natural[cu;j]))
 (ann:derives G(seen P n D A ca0 va))(kid:derives G(row P n Zero z a V e V))(cl:derives G(row P n Zero z U A d A))
 (ih:derives G(ih0 P N parent))(strict:derives G(Le(Succ i)parent)):
 derives G(And(lower P(slot n D z S0 U V A ca i cu j)a V e A d)(typed N n D V A)).
Proof.
 pose(s:=slot n D z S0 U V A ca i cu j).
 assert(ent:derives G(ArithmeticFusedMarkedCallee.inputs P s a V e A d)).
 { apply and_intro;[exact src|apply and_intro;[exact arg|apply and_intro;[exact domain|apply and_intro;[exact num|apply and_intro;assumption]]]]. }
 pose(line:=ArithmeticFusedExposedCalleeRow.from_sorted_using G P v s a V e A d ca0 va parent mp cash bounds ent ann
   (ArithmeticDevelopedLowerSortReturn.ByReturn N pn ih)strict).
 assert(nv:derives G(nf P n V))by(unfold lower,ArithmeticCapturedLowerEntry.row in line;field line).
 apply and_intro;[exact line|apply and_intro;[exact(ArithmeticFusedReturnGradeInduction.lower G P N parent s a V e A d ih strict line)|
 exact(ArithmeticTypedSourceTransfer.auxiliary G P N ArithmeticNormalizedProgram.Normal _ pn nv)]].
Qed.

Theorem at_fields G O Q P N parent n D S0 z c a T U H ca i cu j cv jv x h script A b B ca0 va cb0 vb V e
 (v:=budget O Q)(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (pn:derives G(inc P N))(cash:derives G(space v P))(src:derives G(inp O n D z S0 ca i))
 (original:derives G(parts O(Succ n)(xt D S0)(vt c)a T U H cu j cv jv x h script))
 (normal:derives G(nf O(Succ n)a))(shape:derives G(Eq z(lam A b)))(decl:derives G(fields O n D A b S0 B ca0 va cb0 vb))
 (hit:derives G(raw Q Natural[c;Zero]))(kid:derives G(row Q n Zero z a V e V))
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
 pose(br:=ArithmeticDevelopedPhysicalOperandPredecessor.copy G Q P n z a V e V qp kid).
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
  (rn f ca)(rn f i)(rn f cu)(rn f j)(rn f ca0)(rn f va)(rn f V)(rn f e)d
  ltac:(lift more mp conditions_rename)ltac:(lift more pn ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more cash ArithmeticFusedExposedCalleeRow.space_ren)bounds
  ltac:(lift more sx ArithmeticSourceBinderOffsets.input_ren)ap1 up1 ltac:(lift more np fact_rename)ltac:(lift more ann ArithmeticWorkerBodyLabelledLambda.sorted_rename)
  ltac:(lift more br ArithmeticCapturedBinderRows.row_ren)cl ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)(more _ strict))).
Qed.
Local Lemma at_rule G O Q P N parent n D S0 z c a T U H ca i cu j cv jv x h script A b V e
 (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))(src:derives G(inp O n D z S0 ca i))
 (original:derives G(parts O(Succ n)(xt D S0)(vt c)a T U H cu j cv jv x h script))
 (normal:derives G(nf O(Succ n)a))(shape:derives G(Eq z(lam A b)))(hit:derives G(raw Q Natural[c;Zero]))
 (kid:derives G(row Q n Zero z a V e V))(ih:derives G(ih0 P N parent))(strict:derives G(Le(Succ i)parent)):derives G(typed N n D V A).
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
 (rn f x)(rn f h)(rn f script)(rn f A)(rn f b)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)(rn f V)(rn f e));
 [lift more mo conditions_rename|lift more mq conditions_rename|lift more mp conditions_rename|lift more pn ArithmeticTypedSourceTransfer.includes_rename|
  pose proof(more _ cash)as v;rewrite ArithmeticFusedExposedCalleeRow.space_ren,budget_ren in v;exact v|
  lift more src ArithmeticSourceBinderOffsets.input_ren|exact old|lift more normal ArithmeticHereditaryNormalSyntax.normal_rename|exact literal|exact decl|
  lift more hit fact_rename|lift more kid ArithmeticCapturedBinderRows.row_ren|lift more ih ArithmeticFusedReturnGradeInduction.prior_ren|exact(more _ strict)].
Qed.

Theorem at_body G O Q P N parent n D S0 z c a T ca i A b V e
 (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))(pn:derives G(inc P N))
 (cash:derives G(space(budget O Q)P))(src:derives G(inp O n D z S0 ca i))
 (typed0:derives G(ty O(Succ n)(xt D S0)(app(vt c)a)T))(nf0:derives G(nf O(Succ n)(app(vt c)a)))
 (shape:derives G(Eq z(lam A b)))(hit:derives G(raw Q Natural[c;Zero]))(kid:derives G(row Q n Zero z a V e V))
 (ih:derives G(ih0 P N parent))(strict:derives G(Le(Succ i)parent)):derives G(typed N n D V A).
Proof.
 pose(na:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo nf0).
 eapply(ArithmeticNormalizedApplicationOrigin.observe G O(Succ n)(xt D S0)(vt c)a T _ mo typed0 na).
 intros J f U H cu j cv jv x h script more old;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in old.
 pose proof(more _ shape)as literal;cbn[rename_formula]in literal;rewrite ArithmeticBinaryConstructors.binary_rename in literal.
 eapply(at_rule J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f N)
  (rn f parent)(rn f n)(rn f D)(rn f S0)(rn f z)(rn f c)(rn f a)(rn f T)U H(rn f ca)(rn f i)cu j cv jv x h script(rn f A)(rn f b)(rn f V)(rn f e));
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
Theorem at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A b V e
 (M:=obs X)(body:=app(vt c)a)(mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (shape:derives G(Eq z(lam A b)))(hit:derives G(raw Q Natural[c;Zero]))(kid:derives G(row Q n Zero z a V e V))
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
 exact(at_body G O Q P N(o 9)n D ann z c a(o 1)(o 2)(o 3)A b V e mo mq mp pn cash actual
   (and_left _ _ _ src0)(and_right _ _ _ src0)shape hit kid ih ltac:(field mark0)).
Qed.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation pure:=ArithmeticBinderSkeletonCertified.pure.
Local Abbreviation purchase:=ArithmeticDevelopedEnclosingVariablePayment.purchase.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Lemma ret_ren K L n D x C r a b i j g w h y f:rename_formula f(ret K L n D x C r a b i j g w h y)=
 ret(rename_parameters f K)(rename_parameters f L)(rn f n)(rn f D)(rn f x)(rn f C)(rr f r)(rn f a)(rn f b)(rn f i)(rn f j)(rn f g)(rn f w)(rn f h)(rn f y).
Proof. unfold ret;cbn[rename_formula];rewrite ArithmeticCapturedLowerEntry.row_ren,ArithmeticTypedEnvironmentSyntax.typing_rename;reflexivity. Qed.

(** The previously exposed residual at the kept parent now receives the
    typed normal argument in the exact annotation chosen by its sibling. *)
Theorem at_request G X K L O Q P N R n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a
 (M:=obs X)(body:=app(vt c)a)(mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (ih:derives G(ih0 P N(o 9)))
 (pay:forall J f V e A b,mv G J f->derives J(row(rename_parameters f Q)(rn f n)Zero(rn f z)(rn f a)V e V)->
  derives J(raw(rename_parameters f Q) Natural[rn f c;Zero])->derives J(Eq(rn f z)(lam A b))->
  derives J(lambda V)->derives J(Not(pure(rn f(normal_bound M))b))->derives J(typed(rename_parameters f N)(rn f n)(rn f D)V A)->
  purchase J(rename_parameters f R)(rn f n)V b):ArithmeticDevelopedEnclosingVariablePayment.demand G M Q R n z c a.
Proof.
 intros J f V e A b more kid hit shape nv missing.
 apply(pay J f V e A b more kid hit shape nv missing).
 pose proof(more _ outer)as outer1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in outer1.
 pose proof(more _ head)as sh;cbn[rename_formula]in sh;unfold body in sh;rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in sh.
 exact(at_site J(ArithmeticSelectedStampWitness.ren f X)(rename_parameters f K)(rename_parameters f L)(rename_parameters f O)(rename_parameters f Q)
  (rename_parameters f P)(rename_parameters f N)(rn f n)(rn f D)(rn f fn)(rn f x)(rn f z)(rn f C)(rn f T)(rr f r)(rr f o)
  (rn f a0)(rn f b0)(rn f i0)(rn f j0)(rn f g0)(rn f w0)(rn f h0)(rn f endpoint)(rn f ann)(rn f c)(rn f a)A b V e
  ltac:(lift more mm conditions_rename)ltac:(lift more mo conditions_rename)ltac:(lift more mq conditions_rename)ltac:(lift more mp conditions_rename)
  ltac:(lift more ko ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more lo ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(lift more so ArithmeticTypedSourceTransfer.includes_rename)ltac:(lift more pn ArithmeticTypedSourceTransfer.includes_rename)
  ltac:(pose proof(more _ cash)as v;rewrite ArithmeticFusedExposedCalleeRow.space_ren,budget_ren in v;exact v)
  ltac:(lift more inner ArithmeticOriginalApplicationOccurrences.origin_ren)outer1 ltac:(lift more prev ret_ren)sh shape hit kid ltac:(lift more ih ArithmeticFusedReturnGradeInduction.prior_ren)).
Qed.
End ArithmeticDevelopedEnclosingOperandTyping.
Print Assumptions ArithmeticDevelopedEnclosingOperandTyping.at_shift.
Print Assumptions ArithmeticDevelopedEnclosingOperandTyping.at_domain.
Print Assumptions ArithmeticDevelopedEnclosingOperandTyping.at_reads.
Print Assumptions ArithmeticDevelopedEnclosingOperandTyping.at_fields.
Print Assumptions ArithmeticDevelopedEnclosingOperandTyping.at_body.
Print Assumptions ArithmeticDevelopedEnclosingOperandTyping.at_site.
Print Assumptions ArithmeticDevelopedEnclosingOperandTyping.at_request.
