(** At a retained firing the original application's dependent substitution
    and the selected declaration determine the same raw hidden classifier.
    The square uses the original cutoff and the actual raw operand. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets
 ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDevelopedApplicationInputs ArithmeticFusedSelectedResultProduct
 ArithmeticFusedSelectedResultTrace ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticFusedPathDeclarationSquare
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticFusedRetainedSelectedDomain ArithmeticFusedPathDeclarationHead
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedStampedFiring ArithmeticFusedSymbolicVariableDepth ArithmeticFusedRetainedPaidReturn ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroHead
 ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicClassifierAdvance ArithmeticLiftedPassConstructors
 ArithmeticFusedSymbolicScopedPass ArithmeticLiftedPassFunctionality ArithmeticLiftedPassProgram ArithmeticGuardedSubstitutionSweep.
Module ArithmeticFusedStampedClassifierSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sm:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation pi:=(binary TPi). Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation line:=ArithmeticFusedPathDeclarationNeutralSquare.line. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Definition output G k u tr x B Z:=forall J f old,mv G J f->wit J Substitute[rn f k;rn f u;rn f tr;old]->
 wit J Substitute[Zero;rn f x;rn f B;old]->derives J(rename_formula f Z).
Definition carry G k u tr x B Z J f(m:mv G J f)(go:output G k u tr x B Z):output J(rn f k)(rn f u)(rn f tr)(rn f x)(rn f B)(rename_formula f Z).
Proof.
 intros H g old more left right;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in left;repeat rewrite rename_term_comp in right.
 exact(go H _ old(join _ _ _ _ _ m more)left right).
Qed.

Lemma with_components G Q n k u a V tr hc X ar B ur Z (mq:derives G(conditions Q))(cut:derives G(Le k n))
 (su:sc G n u)(sa:sc G(Succ n)a)(sv:sc G(Succ(Succ n))V)(head:derives G(read Q(Succ n)tr hc X))
 (initial:wit G Substitute[Zero;a;V;tr])(shift:wit G Shift[Zero;u;ur])(right:wit G Substitute[Succ k;ur;V;B])(arg:wit G Substitute[k;u;a;ar])
 (go:output G k u tr ar B Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedApplicationInputs.both G Q n k u tr hc X Z mq cut su head);intros J f old point m orig _ _.
 eapply(ArithmeticFusedPathDeclarationSquareRows.collect J(rn f n)(rn f k)(rn f u)(rn f a)(rn f V)(rn f tr)(rn f ar)(rn f B)(rn f ur)old _
 (m _ cut)(sm _ _ _ _ _ m sv)(sm _ _ _ _ _ m sa)(sm _ _ _ _ _ m su)(wm _ _ _ _ _ m initial)orig(wm _ _ _ _ _ m shift)(wm _ _ _ _ _ m right)(wm _ _ _ _ _ m arg)).
 intros H g W R more data;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in data.
 pose(both:=join _ _ _ _ _ m more);pose(fg:=fun i=>g(f i)).
 eapply(ArithmeticFusedSelectedResultTrace.interchanged H W R(rn fg n)(rn fg k)(rn fg u)(rn fg a)(rn fg V)(rn fg tr)(rn fg ar)(rn fg B)(rn fg ur)(rn g old)_ data).
 intros L h end0 physical;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in physical.
 pose(tail:=join _ _ _ _ _ more end0). pose(first0:=wm _ _ _ _ _ tail orig);cbn[map]in first0;rewrite !rename_term_comp in first0.
 apply(go L _ (rn(fun i=>h(g i))old)(join _ _ _ _ _ both end0));[exact first0|exact physical].
Qed.

Theorem from_product G Q n k u a U V tr hc X ar A B Z (mq:derives G(conditions Q))(cut:derives G(Le k n))
 (su:sc G n u)(sa:sc G(Succ n)a)(sv:sc G(Succ(Succ n))V)(head:derives G(read Q(Succ n)tr hc X))
 (initial:wit G Substitute[Zero;a;V;tr])(whole:wit G Substitute[k;u;pi U V;pi A B])(arg:wit G Substitute[k;u;a;ar])
 (go:output G k u tr ar B Z):derives G Z.
Proof.
 eapply(ArithmeticFusedSelectedResultProduct.product G k u U V(pi A B)Z whole).
 intros J f ur l b m eq shift left [W[R[mr cod]]];rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 pose(same:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq)).
 assert(right:wit J Substitute[Succ(rn f k);ur;rn f V;rn f B]).
 { exists W,R;split;[exact mr|eapply ArithmeticFactTransport.transport;[|exact cod];eqs]. }
 exact(with_components J(rename_parameters f Q)(rn f n)(rn f k)(rn f u)(rn f a)(rn f V)(rn f tr)(rn f hc)(rn f X)(rn f ar)(rn f B)ur _
 ltac:(lift m mq conditions_rename)(m _ cut)(sm _ _ _ _ _ m su)(sm _ _ _ _ _ m sa)(sm _ _ _ _ _ m sv)ltac:(lift m head ArithmeticTypedSourcePackets.read_rename)
 (wm _ _ _ _ _ m initial)shift right(wm _ _ _ _ _ m arg)(carry _ _ _ _ _ _ _ _ _ m go)).
Qed.

Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation point:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam).
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.

Lemma selected G Q N F T R budget v r p q root s D C V0 j name f a X U V ca av cb bv tr hc ha x A B Z
 (n:=s 0)(k:=s 2)(u:=s 3)(M:=dst F T R)(base:basis G Q F T R budget v r p q root s D C)
 (pt:derives G(point Q F r n k(s 1)D u V0))(prod:derives G(Eq V0(pi A B)))(idx:derives G(ArithmeticTypedSourcePackets.nat_value Q name k))
 (operator0:derives G(ArithmeticTypedEnvironmentSyntax.typing Q(Succ n)(s 1)(var name)(pi U V)))
 (parts:derives G(mix Q N j(Succ n)(s 1)f a X U V ca av cb bv tr hc ha))(arg:derives G(raw Q k u a x))
 (go:output G k u tr x B Z):derives G Z.
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationHead.ready base). pose(mq:=and_left _ _ _ cfg). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(bounds:=ArithmeticFusedPathDeclarationHead.small base). pose(room:=ArithmeticFusedPathDeclarationHead.funds base).
 pose(cover:=ArithmeticFusedRetainedSelectedDomain.covers _ _ _ _ bounds room).
 pose(operand:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ parts)))).
 pose(cod:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts))))).
 pose(sa:=ArithmeticFusedMarkedCallerReturn.source_scope _ _ _ _ _ _ _ mq mm cover operand).
 pose(sv:=ArithmeticFusedMarkedCallerReturn.source_scope _ _ _ _ _ _ _ mq mm cover cod).
 pose(path:=and_left _ _ _ (and_right _ _ _ (ArithmeticFusedPathDeclarationHead.physical base))).
 pose(age:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (ArithmeticFusedPathDeclarationHead.start base))path).
 assert(cut:derives G(Le k n))by(eapply right_equality;[exact age|apply ArithmeticDigitBounds.extend_left]).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 operand)(and_right _ _ _ bounds))).
 pose(uu:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[k;u;a;x]1 arg))(and_left _ _ _ bounds)).
 pose(top:=increasing 652 G v).
 pose(su:=ArithmeticFusedRetainedPaidReturn.scope G M v n u mm(and_left _ _ _ room)(transitive _ _ _ _ nn top)(transitive _ _ _ _ uu top)
  (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt)))).
 pose(full:=ArithmeticFusedRetainedSelectedDomain.classifier G Q F T R budget v r p q root s D C V0 name(pi U V)base pt idx operator0).
 assert(whole:derives G(raw M k u(pi U V)(pi A B)))by(eapply ArithmeticFactTransport.transport;[|exact full];eqs).
 exact(from_product G Q n k u a U V tr hc X x A B Z mq cut su sa sv ltac:(field parts)
  (line _ _ _ _ mq ltac:(field parts))(line _ _ _ _ mm whole)(line _ _ _ _ mq arg)go).
Qed.

Theorem at_site G Q N F T R budget v r p q root s D C V0 j f a X U V ca av cb bv tr hc ha x A b B Z
 (n:=s 0)(k:=s 2)(u:=s 3)(base:basis G Q F T R budget v r p q root s D C)
 (mn:derives G(conditions N))(pt:derives G(point Q F r n k(s 1)D u V0))(prod:derives G(Eq V0(pi A B)))
 (normal:derives G(nf N(Succ n)(binary TApp f a)))(parts:derives G(mix Q N j(Succ n)(s 1)f a X U V ca av cb bv tr hc ha))
 (fn:derives G(raw Q k u f(lam A b)))(arg:derives G(raw Q k u a x))
 (go:output G k u tr x B Z):derives G Z.
Proof.
 eapply(ArithmeticFusedStampedFiring.select G Q N j n k(s 1)u f a X U V ca av cb bv tr hc ha A b Z(and_left _ _ _ (ArithmeticFusedPathDeclarationHead.ready base))mn normal parts fn).
 intros J e name m idx operator0 hit old.
 pose proof(m _ prod)as pr;cbn[rename_formula]in pr;rewrite ArithmeticBinaryConstructors.binary_rename in pr.
 exact(selected J(rename_parameters e Q)(rename_parameters e N)(Oren e F)(rn e T)(rn e R)(rn e budget)(rn e v)(rr e r)(rr e p)(rr e q)(rr e root)(rr e s)(rn e D)(rn e C)
 (rn e V0)(rn e j)name(rn e f)(rn e a)(rn e X)(rn e U)(rn e V)(rn e ca)(rn e av)(rn e cb)(rn e bv)(rn e tr)(rn e hc)(rn e ha)(rn e x)(rn e A)(rn e B)_
 (ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base)ltac:(lift m pt ArithmeticFusedSymbolicOffsetEvidence.point_ren)pr idx operator0
 ltac:(lift m parts ArithmeticFusedPathDeclarationApplicationSource.mixture_ren)ltac:(lift m arg fact_rename)(carry _ _ _ _ _ _ _ _ _ m go)).
Qed.


Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation tables:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Definition sweep_output G n B passed old Z:=forall J e fresh,mv G J e->sc J(rn e n)(rn e passed)->
 adv J(rn e n)(rn e B)(rn e passed)(rn e old)fresh->derives J(rename_formula e Z).
Lemma sweep_up G n B passed old Z J e (m:mv G J e)(go:sweep_output G n B passed old Z):
 sweep_output J(rn e n)(rn e B)(rn e passed)(rn e old)(rename_formula e Z).
Proof.
 intros L g fresh more scope edge;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !rename_term_comp in scope;rewrite !rename_term_comp in edge.
 exact(go L _ fresh(join _ _ _ _ _ m more)scope edge).
Qed.

Lemma sweep G p n B x xl passed vl old Z (tp:derives G(tables p))(mp:derives G(model(p 3)(p 2)(Succ(p 3))))
 (step:derives G(seen p n x xl passed vl))(initial:wit G Substitute[Zero;x;B;old])(sb:sc G(Succ n)B)(sx:sc G n x)(go:sweep_output G n B passed old Z):derives G Z.
Proof.
 destruct initial as [W[R[mr raw0]]].
 eapply(ArithmeticFusedSymbolicScopedPass.realize G p n x xl passed vl Z tp mp step sx);intros J f q m mq av sv.
 pose proof(m _ mr)as mm;rewrite model_rename in mm;pose proof(m _ raw0)as sub;rewrite fact_rename in sub.
 pose(src:=sm _ _ _ _ _ m sx). pose(body:=sm _ _ _ _ _ m sb).
 eapply(ArithmeticFusedSymbolicClassifierAdvance.scope_of J(rn f W)(rn f R)(rn f n)(rn f B)(rn f x)(rn f old)_ mm sub src body).
 intros L g more older;pose proof(more _ mq)as cfg;rewrite ArithmeticParallelPassObservation.frame_rename in cfg.
 pose(sig:=sm _ _ _ _ _ more sv).
 eapply(ArithmeticFusedSymbolicClassifierAdvance.at_pass L(rr g q)(rn g(rn f W))(rn g(rn f R))(rn g(rn f n))(rn g(rn f B))(rn g(rn f x))(rn g(rn f passed))(rn g(rn f old))_
 cfg ltac:(lift more mm model_rename)ltac:(lift more av ArithmeticParallelPassObservation.actual_rename)ltac:(lift more sub fact_rename)
 (sm _ _ _ _ _ more body)(sm _ _ _ _ _ more src)sig older).
 intros D h fresh last edge;exact(sweep_up _ _ _ _ _ _ _ _ more (sweep_up _ _ _ _ _ _ _ _ m go) D h fresh last(sm _ _ _ _ _ last sig)edge).
Qed.

End ArithmeticFusedStampedClassifierSquare.
Print Assumptions ArithmeticFusedStampedClassifierSquare.from_product.
Print Assumptions ArithmeticFusedStampedClassifierSquare.at_site.
Print Assumptions ArithmeticFusedStampedClassifierSquare.sweep.
