(** Pull the two lower receipts at the normal read endpoint back along
    the residual operand reduction to the substitutions of the actual run. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedInterchangedRead ArithmeticFusedPricedInterchange ArithmeticSourceSubstitutionPrefixModels
 ArithmeticFusedFixedStandardRead ArithmeticFusedCopiedFactorRead ArithmeticFusedPaidReadReturn ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticCapturedBinderRows ArithmeticTypedSourcePackets ArithmeticDevelopedSelectedContractum ArithmeticFusedSymbolicClassifierAdvance
 ArithmeticDevelopedInsertionModels ArithmeticDevelopedPhysicalOperand ArithmeticFusedCompactVariableOrigin ArithmeticSourceModelWitnesses
 ArithmeticFusedSymbolicScopedPass ArithmeticProjectedRawInput ArithmeticLiftedPassConstructors ArithmeticLiftedPassFunctionality
 ArithmeticLiftedPassProgram ArithmeticSourceStageSelection ArithmeticTypedSourceTransfer ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction.
From PTSrk.SelfConsistency Require Import ArithmeticDiscreteOrder ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope
 ArithmeticFusedOuterCompareRows ArithmeticHereditaryNormalSyntax ArithmeticGuardedSubstitutionSweep.
Module ArithmeticDevelopedPhysicalOperandTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn := rename_term.
Local Abbreviation rr := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation raw W R a t x := (fact R (Succ W) Substitute [Zero;a;t;x]).
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation row := ArithmeticCapturedBinderRows.row.
Local Abbreviation typed := ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation radius := ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation bounds := ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation fixed := ArithmeticFusedFixedStandardRead.receipt.
Local Abbreviation run := ArithmeticDevelopedSelectedContractum.run.
Local Abbreviation fields := ArithmeticDevelopedSelectedContractum.fields.
Local Opaque ArithmeticTermTowerBounds.iterate.

Definition receipt M v n a t y z :=
 And(raw(syntax_bound M)(syntax_table M)a t y)(fixed M(it 2202 v)n y z).

(** The suffix is read after substituting the operand's read endpoint.
    A counted substitution prefix reconstructs a read at the given physical
    value, including the case where the operand continues to reduce. *)
Lemma component G P Q M W R v n a endpoint h t stable d y after e z
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(mm:derives G(conditions M))
 (small:derives G(bounds P(it 1150 v)))(suffix_size:derives G(Le(normal_bound Q)(it 1451 v)))(paid:derives G(radius v M))
 (operand:derives G(read P n a h endpoint))(part:derives G(read P(Succ n)t d stable))
 (mr:derives G(model W R(Succ W)))(physical:derives G(raw W R a t y))
 (lower:derives G(row Q n Zero endpoint stable after e z)):derives G(receipt M v n a t y z).
Proof.
 pose(bound:=and_right _ _ _ small).
 pose(ax:=fun i=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i operand)bound).
 pose(tx:=fun i=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i part)bound).
 pose(raw0:=ArithmeticFusedPaidReadReturn.raw_at G W R M(it 1150 v)n a t y mr mm
   (ArithmeticFusedCopiedFactorRead.read_scope G P M v n a h endpoint false mp mm small paid operand)
   (ArithmeticFusedCopiedFactorRead.read_scope G P M v(Succ n)t d stable false mp mm small paid part)
   (ax 0)(ax 1)(tx 1)
   ltac:(rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone _ 3413);lia|exact(and_left _ _ _ paid)])physical).
 apply and_intro;[exact(and_right _ _ _ raw0)|].
 pose(s:=ArithmeticFusedInterchangedRead.slots W R Q n a endpoint t stable y after d h).
 assert(data:derives G(ArithmeticSourceSubstitutionPrefixModels.data P s)).
 {unfold ArithmeticSourceSubstitutionPrefixModels.data,s,ArithmeticFusedInterchangedRead.slots;cbn[nth].
  repeat first[solve[exact mp|exact mr|exact physical|exact(original_model _ _ mq)|exact(and_left _ _ _ lower)|exact part|exact operand]|apply and_intro]. }
 pose(suffix:=and_right _ _ _ lower).
 eapply(ArithmeticFusedPricedInterchange.at_factors G P Q s v e z _ data mq suffix).
 - pose(b:=fun i=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ i suffix)suffix_size).
   unfold ArithmeticFusedPricedInterchange.budget;repeat first[solve[field small|exact(b 0)|exact(b 1)|exact(b 2)|exact(b 3)]|apply and_intro].
 - eapply(ArithmeticFusedPricedInterchange.fixed G M v n y z mm).
   + eapply transitive;[exact(ax 0)|apply ArithmeticTermTowerBounds.height_monotone;lia].
   + eapply transitive;[exact(and_left _ _ _ raw0)|rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia].
   + eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone _ 3413);lia|exact(and_left _ _ _ paid)].
   + eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone _ 3413);lia|exact(and_right _ _ _ paid)].
Qed.

Theorem at_run G P Q S M q v m a tag i F l out label s C total value endpoint h t dt B dB b1 e1 z1 b2 e2 z2
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(ms:derives G(conditions S))(mm:derives G(conditions M))
 (compact:derives G(bounds P(it 1150 v)))(qs:derives G(Le(normal_bound Q)(it 1451 v)))(ss:derives G(Le(normal_bound S)(it 1451 v)))(paid:derives G(radius v M))
 (physical:derives G(run(fields q a tag i)F l m out label s))(model0:derives G(model(q 3)(q 2)(Succ(q 3))))
 (advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G m C(s 0)total value)
 (residual:derives G(read P m(s 0)h endpoint))(body:derives G(read P(Succ m)(s 3)dt t))(codomain:derives G(read P(Succ m)C dB B))
 (subject:derives G(row Q m Zero endpoint t b1 e1 z1))(classifier:derives G(row S m Zero endpoint B b2 e2 z2)):
 derives G(And(receipt M v m(s 0)(s 3)out z1)(receipt M v m(s 0)C value z2)).
Proof.
 apply and_intro.
 - exact(component G P Q M(q 3)(q 2)v m(s 0)endpoint h(s 3)t dt out b1 e1 z1 mp mq mm compact qs paid residual body model0 ltac:(field physical)subject).
 - destruct advanced as [W R mr val V T H mt mh edge sc0 sc1].
   exact(component G P S M W R v m(s 0)endpoint h C B dB value b2 e2 z2 mp ms mm compact ss paid residual codomain mr val classifier).
Qed.

Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sc := ArithmeticProjectedRawInput.scoped.
Local Abbreviation tables := ArithmeticLiftedPassConstructors.tables.
Local Abbreviation seen := ArithmeticLiftedPassConstructors.seen.

Lemma receipt_ren M v n a t y z f :
 rename_formula f(receipt M v n a t y z)=receipt(rename_parameters f M)(rn f v)(rn f n)(rn f a)(rn f t)(rn f y)(rn f z).
Proof.
 unfold receipt;cbn[rename_formula];rewrite fact_rename,ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity.
Qed.

(** A normal component quotes to itself. Only the replacement follows the
    remaining reduction in the counted prefix. *)
Lemma normal_component G P Q M W R v b n a endpoint h t y after e z
 (mp:derives G(conditions P))(mq:derives G(conditions Q))(mm:derives G(conditions M))
 (small:derives G(bounds P(it 1150 v)))(size:derives G(Le(normal_bound Q)(it 1451 v)))(paid:derives G(radius v M))
 (syn:derives G(Le(ArithmeticPolynomialWorkerScope.capacity b)(syntax_bound P)))
 (aux:derives G(Le(ArithmeticFusedDomainQuotation.capacity b)(normal_bound P)))(nb:derives G(Le(Succ n)b))(tb:derives G(Le t b))
 (operand:derives G(read P n a h endpoint))(normal:derives G(nf P(Succ n)t))
 (mr:derives G(model W R(Succ W)))(physical:derives G(raw W R a t y))(lower:derives G(row Q n Zero endpoint t after e z)):
 derives G(receipt M v n a t y z).
Proof.
 pose(quote0:=ArithmeticFusedDomainQuotation.quote G P b(Succ n)t mp syn aux nb tb normal).
 eapply(ArithmeticFusedOuterCompareRows.open_quote G P(Succ n)t _ quote0);intros J f more d read0;rewrite receipt_ren.
 pose proof(more _ small)as compact;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in compact.
 pose proof(more _ size)as limit;cbn[rename_formula]in limit;rewrite ArithmeticTermTowerBounds.iterate_rename in limit.
 eapply(component J(rename_parameters f P)(rename_parameters f Q)(rename_parameters f M)(rn f W)(rn f R)(rn f v)(rn f n)(rn f a)(rn f endpoint)
   (rn f h)(rn f t)(rn f t)d(rn f y)(rn f after)(rn f e)(rn f z)ltac:(lift more mp conditions_rename)ltac:(lift more mq conditions_rename)
   ltac:(lift more mm conditions_rename)compact limit ltac:(lift more paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)
   ltac:(lift more operand ArithmeticTypedSourcePackets.read_rename)read0 ltac:(lift more mr model_rename)ltac:(lift more physical fact_rename)
   ltac:(lift more lower ArithmeticCapturedBinderRows.row_ren)).
Qed.

(** Use the pre-sweep read obtained from the booked source. The genuine run
    preserves its endpoint, and supplies a shorter residual script which is
    recovered in the named component checker. *)
Theorem swept_endpoint G K P M q n a tag i F l out label s k u x h z D A X target
 (mk:derives G(conditions K))(mp:derives G(conditions P))(tab:derives G(tables q))(mr:derives G(model(q 3)(q 2)(Succ(q 3))))
 (scope:sc G n a)(actual:derives G(run(fields q a tag i)F l n out label s))
 (book:derives G(row K n k u x a h z))(type0:derives G(typed M n D z A))
 (source_size:derives G(Le(normal_bound K)X))(run_size:derives G(Le(q 3)X))
 (bs:derives G(Le(it 164 X)(syntax_bound P)))(bn:derives G(Le(it 164 X)(normal_bound P)))
 (go:forall J f e,mv G J f->derives J(Le e(rn f h))->derives J(typed(rename_parameters f M)(rn f n)(rn f D)(rn f z)(rn f A))->
      derives J(read(rename_parameters f P)(rn f n)(rn f(s 0))e(rn f z))->derives J(rename_formula f target)):derives G target.
Proof.
 pose(before:=and_right _ _ _ book).
 assert(edge:derives G(seen q n a tag(s 0)(s 1)))by(field actual).
 assert(sub0:derives G(raw(q 3)(q 2)(s 0)(s 3)out))by(field actual).
 pose(small:=fun j=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ j before)source_size).
 assert(value:derives G(Le(s 0)X))by(exact(transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[Zero;s 0;s 3;out]1 sub0))run_size)).
 eapply(ArithmeticDevelopedPhysicalOperand.swept G K q n a tag(s 0)(s 1)h z target mk tab mr scope edge before).
 intros J f Q e more mq incl shorter rd;eapply(go J f e more shorter ltac:(lift more type0 ArithmeticFusedCompactVariableOrigin.typed_ren)).
 eapply(ArithmeticFusedPaidReadReturn.recover J Q(rename_parameters f P)(rn f X)(rn f n)(rn f(s 0))e(rn f z)mq ltac:(lift more mp conditions_rename)).
 - pose proof(more _ bs)as fit;cbn[rename_formula]in fit;rewrite ArithmeticTermTowerBounds.iterate_rename in fit;exact fit.
 - pose proof(more _ bn)as fit;cbn[rename_formula]in fit;rewrite ArithmeticTermTowerBounds.iterate_rename in fit;exact fit.
 - exact(more _ (small 0)).
 - exact(more _ value).
 - exact(transitive _ _ _ _ shorter(more _ (small 2))).
 - exact(more _ (small 3)).
 - exact rd.
Qed.

(** Instantiate the lower subject and classifier rows with the typed read
    endpoint. Pull both rows back to the physical substitutions, preserving
    their distinct raw values and their common destination checker. *)
Theorem from_endpoint G K P Q S M O q v b X n D a tag i F l out label s k u x h z A C total value b1 e1 z1 b2 e2 z2
 (mk:derives G(conditions K))(mp:derives G(conditions P))(mq:derives G(conditions Q))(ms:derives G(conditions S))(mm:derives G(conditions M))
 (tab:derives G(tables q))(mr:derives G(model(q 3)(q 2)(Succ(q 3))))(scope:sc G n a)
 (physical:derives G(run(fields q a tag i)F l n out label s))(advanced:ArithmeticFusedSymbolicClassifierAdvance.advanced G n C(s 0)total value)
 (book:derives G(row K n k u x a h z))(type0:derives G(typed O n D z A))
 (source_size:derives G(Le(normal_bound K)X))(run_size:derives G(Le(q 3)X))
 (bs:derives G(Le(it 164 X)(syntax_bound P)))(bn:derives G(Le(it 164 X)(normal_bound P)))
 (compact:derives G(bounds P(it 1150 v)))(qs:derives G(Le(normal_bound Q)(it 1451 v)))(ss:derives G(Le(normal_bound S)(it 1451 v)))(paid:derives G(radius v M))
 (syn:derives G(Le(ArithmeticPolynomialWorkerScope.capacity b)(syntax_bound P)))(aux:derives G(Le(ArithmeticFusedDomainQuotation.capacity b)(normal_bound P)))
 (nb:derives G(Le(Succ n)b))(tb:derives G(Le(s 3)b))(cb:derives G(Le C b))
 (body:derives G(nf P(Succ n)(s 3)))(codomain:derives G(nf P(Succ n)C))
 (lower:derives G(typed O n D z A)->derives G(And(row Q n Zero z(s 3)b1 e1 z1)(row S n Zero z C b2 e2 z2))):
 derives G(And(typed O n D z A)(And(receipt M v n(s 0)(s 3)out z1)(receipt M v n(s 0)C value z2))).
Proof.
 pose(children:=lower type0).
 apply and_intro;[exact type0|].
 eapply(swept_endpoint G K P O q n a tag i F l out label s k u x h z D A X _ mk mp tab mr scope physical book type0 source_size run_size bs bn).
 intros J f e more shorter typed0 residual;cbn[rename_formula];rewrite !receipt_ren.
 pose proof(more _ compact)as comp;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in comp.
 pose proof(more _ syn)as sy;cbn[rename_formula]in sy;rewrite ArithmeticPolynomialWorkerScope.capacity_rename in sy.
 pose proof(more _ aux)as au;cbn[rename_formula]in au;rewrite ArithmeticFusedDomainQuotation.capacity_rename in au.
 pose proof(more _ qs)as qsize;cbn[rename_formula]in qsize;rewrite ArithmeticTermTowerBounds.iterate_rename in qsize.
 pose proof(more _ ss)as ssize;cbn[rename_formula]in ssize;rewrite ArithmeticTermTowerBounds.iterate_rename in ssize.
 pose(p1:=rename_parameters f P);pose(m1:=rename_parameters f M).
 pose(mp1:=ltac:(lift more mp conditions_rename):derives J(conditions p1)).
 pose(mm1:=ltac:(lift more mm conditions_rename):derives J(conditions m1)).
 pose(room:=ltac:(lift more paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren):derives J(radius(rn f v)m1)).
 assert(output:derives G(raw(q 3)(q 2)(s 0)(s 3)out))by(field physical).
 apply and_intro.
 - eapply(normal_component J p1(rename_parameters f Q)m1(rn f(q 3))(rn f(q 2))(rn f v)(rn f b)(rn f n)(rn f(s 0))(rn f z)e(rn f(s 3))(rn f out)(rn f b1)(rn f e1)(rn f z1)
    mp1 ltac:(lift more mq conditions_rename)mm1 comp qsize room sy au(more _ nb)(more _ tb)residual
    ltac:(lift more body ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift more mr model_rename)ltac:(lift more output fact_rename)
    ltac:(lift more (and_left _ _ _ children) ArithmeticCapturedBinderRows.row_ren)).
 - destruct advanced as [W R model0 val V T L mt ml edge sc0 sc1].
   eapply(normal_component J p1(rename_parameters f S)m1(rn f W)(rn f R)(rn f v)(rn f b)(rn f n)(rn f(s 0))(rn f z)e(rn f C)(rn f value)(rn f b2)(rn f e2)(rn f z2)
    mp1 ltac:(lift more ms conditions_rename)mm1 comp ssize room sy au(more _ nb)(more _ cb)residual
    ltac:(lift more codomain ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift more model0 model_rename)ltac:(lift more val ArithmeticGuardedSubstitutionSweep.raw_ren)
    ltac:(lift more (and_right _ _ _ children) ArithmeticCapturedBinderRows.row_ren)).
Qed.
End ArithmeticDevelopedPhysicalOperandTransport.
Print Assumptions ArithmeticDevelopedPhysicalOperandTransport.component.
Print Assumptions ArithmeticDevelopedPhysicalOperandTransport.at_run.
Print Assumptions ArithmeticDevelopedPhysicalOperandTransport.normal_component.
Print Assumptions ArithmeticDevelopedPhysicalOperandTransport.swept_endpoint.
Print Assumptions ArithmeticDevelopedPhysicalOperandTransport.from_endpoint.
