(** Recover the domain, body and dependent classifier of the lambda that
    the selected argument returns. The original operator lookup supplies
    two shifts, and the retained constructor supplies the actual lifted
    replacement at cutoff one. All three reads use the enclosing payer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFusedSymbolicDeclarationRead ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroSelection ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticProjectedRawInput ArithmeticProjectedNormalInputs ArithmeticCapturedBinderRows ArithmeticShiftCancellation ArithmeticDevelopedGapPrice
 ArithmeticSubstitutionCrossModel ArithmeticProjectedNestedHistories ArithmeticCapturedBetaEndpoint ArithmeticTypedSourceTransfer ArithmeticModelCarrier ArithmeticShiftScope ArithmeticAuxiliaryScope
 ArithmeticCallSyntax ArithmeticSuccessorDeductions ArithmeticFusedRetainedLambda ArithmeticFusedLambdaComponents ArithmeticFusedSelectedResultWeakening
 ArithmeticDevelopedEnclosingOperandTyping ArithmeticDevelopedEnclosingNestedBinder ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticFusedZeroHead ArithmeticFusedCompactVariableOrigin ArithmeticNormalizedApplicationOrigin ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticDevelopedEnclosingOperator ArithmeticDevelopedEnclosingPayment ArithmeticDevelopedEnclosingVariablePayment ArithmeticFusedExposedCalleeRow
 ArithmeticFusedReturnGradeInduction ArithmeticDevelopedSignedEnclosingReturn ArithmeticSourceBinderOffsets ArithmeticDiscreteOrder ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram.
Module ArithmeticDevelopedEnclosingBinderComponents.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation raw Q p xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))p xs).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation box:=ArithmeticProjectedNormalInputs.box.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation vt:=(unary TVar). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation app:=(binary TApp). Local Abbreviation ls:=ArithmeticFusedLambdaComponents.fields. Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation hist Q:=(ArithmeticFusedRetainedLambda.fields(syntax_bound Q)(syntax_table Q)).
Local Abbreviation kept Q:=(ArithmeticFusedRetainedLambda.retained(syntax_bound Q)(syntax_table Q)).
Local Ltac fee m h:=let v:=fresh in pose proof(m _ h)as v;cbn[rename_formula]in v;rewrite ArithmeticTermTowerBounds.iterate_rename in v;exact v.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Opaque ArithmeticTermTowerBounds.iterate.

Local Lemma at_identified G M P v n k z old body Z (mm:derives G(conditions M))(mp:derives G(conditions P))
 (norm:derives G(nf M n old))(identify:forall J f x,mv G J f->ArithmeticProjectedRawInput.value J(rn f v)(rn f n)(rn f k)(rn f z)(rn f body)x->derives J(Eq x(rn f old)))(sz:sc G n z)(sb:sc G(Succ n)body)
 (cut:derives G(Le k n))(dn:derives G(Le n v))(dz:derives G(Le z v))(db:derives G(Le body v))
 (sy:derives G(Le(it 306 v)(syntax_bound P)))(au:derives G(Le(it 306 v)(normal_bound P)))
 (go:forall J f d,mv G J f->derives J(row(rename_parameters f P)(rn f n)(rn f k)(rn f z)(rn f body)(rn f old)d(rn f old))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticProjectedRawInput.observe G v n k z body Z sz sb cut dn dz db);intros J f x m value.
 pose(e:=identify J f x m value).
 assert(nx:derives J(nf(rename_parameters f M)(rn f n)x)).
 {eapply ArithmeticFactTransport.transport;[|lift m norm ArithmeticHereditaryNormalSyntax.normal_rename];repeat first[split|apply eq_reflexivity|apply symmetry;exact e|exact tt]. }
 eapply(ArithmeticDevelopedGapPrice.fixed J(rename_parameters f P)(rename_parameters f M)(rn f v)(rn f n)(rn f k)(rn f z)(rn f body)x _
 ltac:(lift m mp conditions_rename)ltac:(lift m mm conditions_rename)nx ltac:(fee m sy)ltac:(fee m au)(m _ dn)value).
 intros K g d more pair;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in pair;repeat rewrite rename_term_comp in pair.
 pose proof(more _ e)as same;cbn[rename_formula]in same;rewrite rename_term_comp in same.
 apply(go K _ d(join _ _ _ _ _ m more));apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pair)| |exact(and_right _ _ _ pair)];eqs.
Qed.

Theorem at_cutoff G M P v n k z old body Z (mm:derives G(conditions M))(mp:derives G(conditions P))
 (norm:derives G(nf M n old))(sh:derives G(raw M Shift[k;old;body]))(sz:sc G n z)(sb:sc G(Succ n)body)
 (cut:derives G(Le k n))(dn:derives G(Le n v))(dz:derives G(Le z v))(db:derives G(Le body v))
 (sy:derives G(Le(it 306 v)(syntax_bound P)))(au:derives G(Le(it 306 v)(normal_bound P)))
 (go:forall J f d,mv G J f->derives J(row(rename_parameters f P)(rn f n)(rn f k)(rn f z)(rn f body)(rn f old)d(rn f old))->derives J(rename_formula f Z)):derives G Z.
Proof.
 refine(at_identified G M P v n k z old body Z mm mp norm _ sz sb cut dn dz db sy au go).
 intros J f x m value;exact(ArithmeticShiftCancellation.cross_model J _ _ _ _ (rn f k)(rn f z)(rn f old)(rn f body)x
 ltac:(lift m (original_model _ _ mm) model_rename)(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ value)
 ltac:(lift m sh fact_rename)(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ value)).
Qed.

Theorem at_raw G M Q P v n k z old body Z (mm:derives G(conditions M))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (norm:derives G(nf M n old))(seen:derives G(raw Q Substitute[k;z;body;old]))(sz:sc G n z)(sb:sc G(Succ n)body)
 (cut:derives G(Le k n))(dn:derives G(Le n v))(dz:derives G(Le z v))(db:derives G(Le body v))
 (sy:derives G(Le(it 306 v)(syntax_bound P)))(au:derives G(Le(it 306 v)(normal_bound P)))
 (go:forall J f d,mv G J f->derives J(row(rename_parameters f P)(rn f n)(rn f k)(rn f z)(rn f body)(rn f old)d(rn f old))->derives J(rename_formula f Z)):derives G Z.
Proof.
 refine(at_identified G M P v n k z old body Z mm mp norm _ sz sb cut dn dz db sy au go).
 intros J f x m value.
 eapply ArithmeticSubstitutionCrossModel.unique;[exact(ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ value)|lift m (original_model _ _ mq) model_rename|
 exact(ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ value)|lift m seen fact_rename].
Qed.


Theorem at_scopes G M Q n z raised L0 K0 Z (mm:derives G(conditions M))(mq:derives G(conditions Q))
 (nz:derives G(nf M n z))(nl:derives G(nf M(Succ n)L0))(nk:derives G(nf M(Succ(Succ n))K0))(shifted:derives G(raw Q Shift[Zero;z;raised]))
 (go:forall J f,mv G J f->sc J(rn f n)(rn f z)->sc J(Succ(rn f n))(rn f raised)->
 sc J(Succ(rn f n))(rn f L0)->sc J(Succ(Succ(rn f n)))(rn f K0)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(w:=sum[box M n z;box M(Succ n)L0;box M(Succ(Succ n))K0;syntax_bound Q;invoke Scope[Succ n;raised]]).
 eapply(ArithmeticProjectedRawInput.fresh G w);intros J f R more mr.
 pose(mj:=ltac:(lift more mm conditions_rename):derives J(conditions(rename_parameters f M))).
 assert(scope:forall l t,derives G(nf M l t)->derives G(Le(box M l t)w)->derives J(fact R(Succ(rn f w))Scope[rn f l;rn f t])).
 {intros l t normal fit;pose proof(more _ fit)as h;cbn[rename_formula]in h;rewrite ArithmeticProjectedNormalInputs.box_ren in h.
  eapply(ArithmeticAuxiliaryScope.normal_scope J true _ _ _ _ _ _ (rn f l)(rn f t));[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact h]|
  exact(original_model _ _ mj)|exact mr|exact(normal_model _ _ mj)|lift more normal ArithmeticHereditaryNormalSyntax.normal_rename|
  eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact h]]. }
 pose(s0:=scope n z nz ltac:(unfold w;ArithmeticFusedZeroSelection.pick)).
 assert(sr:derives J(fact R(Succ(rn f w))Scope[Succ(rn f n);rn f raised])).
 {eapply(ArithmeticShiftScope.scope_shift _ _ _ (rn f n)Zero(rn f z)(rn f raised)mr s0).
  - eapply ArithmeticModelCarrier.original_fact;[apply(more(Le(syntax_bound Q)w));unfold w;ArithmeticFusedZeroSelection.pick|
    lift more (original_model _ _ mq) model_rename|exact mr|lift more shifted fact_rename].
  - apply(more(Le(invoke Scope[Succ n;raised])w));unfold w;ArithmeticFusedZeroSelection.pick. }
 apply(go J f more);exists(rn f w),R;split;first[exact mr|exact s0|exact sr|exact(scope(Succ n)L0 nl ltac:(unfold w;ArithmeticFusedZeroSelection.pick))|
 exact(scope(Succ(Succ n))K0 nk ltac:(unfold w;ArithmeticFusedZeroSelection.pick))].
Qed.

Definition reserve M Q:=sum[normal_bound M;syntax_bound Q].
Lemma reserve_ren M Q f:rn f(reserve M Q)=reserve(rename_parameters f M)(rename_parameters f Q).
Proof. reflexivity. Qed.
Definition output G P n z raised L0 K0 L K Z:=forall J f d e,mv G J f->
 derives J(row(rename_parameters f P)(rn f n)Zero(rn f z)(rn f L0)(rn f L)d(rn f L))->
 derives J(row(rename_parameters f P)(Succ(rn f n))(Succ Zero)(rn f raised)(rn f K0)(rn f K)e(rn f K))->derives J(rename_formula f Z).
Theorem at_pair G M Q P n z raised L0 K0 L K Z (v:=reserve M Q)(mm:derives G(conditions M))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (nz:derives G(nf M n z))(nl:derives G(nf M(Succ n)L0))(nk:derives G(nf M(Succ(Succ n))K0))
 (nL:derives G(nf M n L))(nK:derives G(nf M(Succ n)K))(shifted:derives G(raw Q Shift[Zero;z;raised]))
 (left:derives G(raw M Shift[Zero;L;L0]))(right:derives G(raw M Shift[Succ Zero;K;K0]))
 (sy:derives G(Le(it 306 v)(syntax_bound P)))(au:derives G(Le(it 306 v)(normal_bound P)))(go:output G P n z raised L0 K0 L K Z):derives G Z.
Proof.
 assert(b:forall i t,derives G(nf M i t)->derives G(And(Le i(normal_bound M))(Le t(normal_bound M)))).
 {intros i t h;apply and_intro;[exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal[i;t]0 h)|
 exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal[i;t]1 h)]. }
 assert(sm:derives G(Le(normal_bound M)v))by(unfold v,reserve;ArithmeticFusedZeroSelection.pick).
 pose(b0:=b _ _ nz);pose(b1:=b _ _ nl);pose(b2:=b _ _ nk).
 assert(br:derives G(Le raised v))by(eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Shift[Zero;z;raised]2 shifted))|unfold v,reserve;ArithmeticFusedZeroSelection.pick]).
 eapply(at_scopes G M Q n z raised L0 K0 Z mm mq nz nl nk shifted);intros J f move sz sr sl sk.
 eapply(at_cutoff J(rename_parameters f M)(rename_parameters f P)(rn f v)(rn f n)Zero(rn f z)(rn f L)(rn f L0)_
 ltac:(lift move mm conditions_rename)ltac:(lift move mp conditions_rename)ltac:(lift move nL ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(lift move left fact_rename)sz sl(zero _ _)(move _ (transitive _ _ _ _ (and_left _ _ _ b0)sm))
 (move _ (transitive _ _ _ _ (and_right _ _ _ b0)sm))(move _ (transitive _ _ _ _ (and_right _ _ _ b1)sm))ltac:(fee move sy)ltac:(fee move au)).
 intros Y g d more lr;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in lr;repeat rewrite rename_term_comp in lr.
 pose(both:=join _ _ _ _ _ move more);pose(fg:=fun i=>g(f i)).
 pose(sr1:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more sr);cbn[rename_term]in sr1;repeat rewrite rename_term_comp in sr1.
 pose(sk1:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more sk);cbn[rename_term]in sk1;repeat rewrite rename_term_comp in sk1.
 eapply(at_cutoff Y(rename_parameters fg M)(rename_parameters fg P)(rn fg v)(Succ(rn fg n))(Succ Zero)(rn fg raised)(rn fg K)(rn fg K0)_
 ltac:(lift both mm conditions_rename)ltac:(lift both mp conditions_rename)ltac:(lift both nK ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(lift both right fact_rename)sr1 sk1(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))
 (both _ (transitive _ _ _ _ (and_left _ _ _ b1)sm))(both _ br)(both _ (transitive _ _ _ _ (and_right _ _ _ b2)sm))ltac:(fee both sy)ltac:(fee both au)).
 intros I h e later rr;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in rr;cbn[rename_term]in rr;repeat rewrite rename_term_comp in rr.
 pose proof(later _ lr)as first0;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp in first0;repeat rewrite rename_term_comp in first0.
 exact(go I _ (rn h d)e(join _ _ _ _ _ both later)first0 rr).
Qed.

Theorem at_shift G O Q n D ann z A b c U B (mo:derives G(conditions O))(mq:derives G(conditions Q))
 (src:derives G(typed O n D z ann))(shape:derives G(Eq z(lam A b)))(num:derives G(raw Q Natural[c;Zero]))
 (op:derives G(ty O(Succ n)(xt D ann)(vt c)(pi U B))):derives G(raw O Shift[Zero;A;U]).
Proof.
 assert(zt:derives G(ty O n D(lam A b)ann))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ src)];eqs).
 assert(zn:derives G(nf O n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ src)];eqs).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 5(normal_bound O));[|exact(ArithmeticFusedLambdaComponents.expose G O n D A b ann mo zt zn)].
 unfold ArithmeticQuantifierBlocks.raise;rewrite fact_rename.
 match goal with |-derives (?F::?C) _=>pose(f:=fun i=>5+i);pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G(normal_bound O)F);pose(decl:=here C F)end.
 pose proof(m _ op)as op1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in op1.
 exact(and_left _ _ _ (ArithmeticDevelopedEnclosingOperandTyping.at_shift J(rename_parameters f O)(rename_parameters f Q)(rn f n)(rn f D)(rn f ann)(rn f c)(rn f A)(Var 4)(rn f U)(rn f B)
  ltac:(lift m mo conditions_rename)ltac:(lift m mq conditions_rename)ltac:(lift m num fact_rename)op1(and_left _ _ _ decl))).
Qed.

Definition route G O Q P n D ann z a U L t K Z:=forall J f L0 t0 raised K0 ca ia cb ib d e,mv G J f->
 derives J(hist(rename_parameters f Q)Zero(rn f z)(rn f a)(rn f L)(rn f t)L0 t0 raised)->
 derives J(ls(rename_parameters f O)(Succ(rn f n))(xt(rn f D)(rn f ann))L0 t0(rn f U)K0 ca ia cb ib)->
 derives J(raw(rename_parameters f O)Shift[Zero;rn f L;L0])->derives J(raw(rename_parameters f O)Shift[Succ Zero;rn f K;K0])->
 derives J(row(rename_parameters f P)(rn f n)Zero(rn f z)L0(rn f L)d(rn f L))->
 derives J(row(rename_parameters f P)(Succ(rn f n))(Succ Zero)raised K0(rn f K)e(rn f K))->derives J(rename_formula f Z).
Local Lemma both_parts G O Q P n D ann z a U A b L t K L0 t0 raised K0 ca ia cb ib Z
 (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (nz:derives G(nf O n z))(na:derives G(nf O(Succ n)a))(zs:derives G(Eq z(lam A b)))(eqA:derives G(Eq A(pi L K)))
 (sh:derives G(raw O Shift[Zero;A;U]))(r:derives G(hist Q Zero z a L t L0 t0 raised))
 (old:derives G(ls O(Succ n)(xt D ann)L0 t0 U K0 ca ia cb ib))
 (sy:derives G(Le(it 306(reserve O Q))(syntax_bound P)))(au:derives G(Le(it 306(reserve O Q))(normal_bound P)))
 (go:route G O Q P n D ann z a U L t K Z):derives G Z.
Proof.
 pose(esh:=and_left _ _ _ old);pose(islam:=and_left _ _ _ r).
 assert(shape:derives G(raw O Shift[Zero;pi L K;pi L0 K0]))by(eapply ArithmeticFactTransport.transport;[|exact sh];eqs).
 pose(links:=ArithmeticFusedSelectedResultWeakening.pieces G _ _ L K L0 K0(original_model _ _ mo)shape).
 assert(na0:derives G(nf O(Succ n)(lam L0 t0)))by(eapply ArithmeticFactTransport.transport;[|exact na];eqs).
 pose(nl:=ArithmeticFusedZeroHead.first G O ArithmeticBinaryConstructors.LamNode(Succ n)L0 t0 mo na0).
 assert(nz0:derives G(nf O n(lam A b)))by(eapply ArithmeticFactTransport.transport;[|exact nz];eqs).
 pose(dom:=ArithmeticFusedZeroHead.first G O ArithmeticBinaryConstructors.LamNode n A b mo nz0).
 assert(nA:derives G(nf O n(pi L K)))by(eapply ArithmeticFactTransport.transport;[|exact dom];eqs).
 pose(nL:=ArithmeticFusedZeroHead.first G O ArithmeticBinaryConstructors.PiNode n L K mo nA).
 pose(nK:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.PiNode n L K mo nA).
 eapply(at_pair G O Q P n z raised L0 K0 L K Z mo mq mp nz nl ltac:(field old)nL nK ltac:(field r)(and_left _ _ _ links)(and_right _ _ _ links)sy au).
 intros J f d e m left right;pose proof(m _ old)as old0;rewrite ArithmeticFusedLambdaComponents.fields_ren,ArithmeticBinaryConstructors.binary_rename in old0.
 exact(go J f(rn f L0)(rn f t0)(rn f raised)(rn f K0)(rn f ca)(rn f ia)(rn f cb)(rn f ib)d e m
 ltac:(lift m r ArithmeticFusedRetainedLambda.fields_ren)old0 ltac:(lift m (and_left _ _ _ links) fact_rename)ltac:(lift m (and_right _ _ _ links) fact_rename)left right).
Qed.
Local Lemma spread G O Q P n D ann z a U L t K Z J f (m:mv G J f)(go:route G O Q P n D ann z a U L t K Z):
 route J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rn f n)(rn f D)(rn f ann)(rn f z)(rn f a)(rn f U)(rn f L)(rn f t)(rn f K)(rename_formula f Z).
Proof.
 intros Y g L0 t0 raised K0 ca ia cb ib d e next h decl left right r1 r2;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in h,decl,left,right,r1,r2.
 repeat rewrite rename_term_comp in h;repeat rewrite rename_term_comp in decl;repeat rewrite rename_term_comp in left;repeat rewrite rename_term_comp in right;repeat rewrite rename_term_comp in r1;repeat rewrite rename_term_comp in r2.
 exact(go Y _ L0 t0 raised K0 ca ia cb ib d e(join _ _ _ _ _ m next)h decl left right r1 r2).
Qed.

Local Lemma at_retained G O Q P n D ann z a U A b L t K L0 t0 raised Z
 (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (nz:derives G(nf O n z))(source:derives G(typed O(Succ n)(xt D ann)a U))(zs:derives G(Eq z(lam A b)))(eqA:derives G(Eq A(pi L K)))
 (sh:derives G(raw O Shift[Zero;A;U]))(r:derives G(hist Q Zero z a L t L0 t0 raised))
 (sy:derives G(Le(it 306(reserve O Q))(syntax_bound P)))(au:derives G(Le(it 306(reserve O Q))(normal_bound P)))
 (go:route G O Q P n D ann z a U L t K Z):derives G Z.
Proof.
 pose(shape:=and_left _ _ _ r).
 assert(oldty:derives G(ty O(Succ n)(xt D ann)(lam L0 t0)U))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ source)];eqs).
 assert(oldnf:derives G(nf O(Succ n)(lam L0 t0)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ source)];eqs).
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 5(normal_bound O));[|exact(ArithmeticFusedLambdaComponents.expose G O(Succ n)(xt D ann)L0 t0 U mo oldty oldnf)].
 unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(f:=fun i=>5+i);pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G(normal_bound O)F);pose(decl:=here C F)end.
 eapply(both_parts J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rn f n)(rn f D)(rn f ann)(rn f z)(rn f a)(rn f U)(rn f A)(rn f b)
 (rn f L)(rn f t)(rn f K)(rn f L0)(rn f t0)(rn f raised)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)_
 ltac:(lift m mo conditions_rename)ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)
 ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m (and_right _ _ _ source) ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(pose proof(m _ zs)as s;cbn[rename_formula]in s;rewrite ArithmeticBinaryConstructors.binary_rename in s;exact s)
 ltac:(pose proof(m _ eqA)as s;cbn[rename_formula]in s;rewrite ArithmeticBinaryConstructors.binary_rename in s;exact s)
 ltac:(lift m sh fact_rename)ltac:(lift m r ArithmeticFusedRetainedLambda.fields_ren)).
 - change(xt(rn f D)(rn f ann))with(rn f(xt D ann));exact decl.
 - fee m sy. - fee m au. - exact(spread _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m go).
Qed.

Theorem at_source G O Q P n D ann z a U A b L t K Z (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (nz:derives G(nf O n z))(source:derives G(typed O(Succ n)(xt D ann)a U))(zs:derives G(Eq z(lam A b)))(eqA:derives G(Eq A(pi L K)))
 (sh:derives G(raw O Shift[Zero;A;U]))(retained:derives G(kept Q Zero z a L t))
 (sy:derives G(Le(it 306(reserve O Q))(syntax_bound P)))(au:derives G(Le(it 306(reserve O Q))(normal_bound P)))
 (go:route G O Q P n D ann z a U L t K Z):derives G Z.
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3(syntax_bound Q));[|exact retained];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(f:=fun i=>3+i);pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(syntax_bound Q)F);pose(decl:=here C F)end.
 pose proof(m _ source)as old;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename in old.
 eapply(at_retained J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rn f n)(rn f D)(rn f ann)(rn f z)(rn f a)(rn f U)(rn f A)(rn f b)(rn f L)(rn f t)(rn f K)
 (Var 2)(Var 1)(Var 0)_ ltac:(lift m mo conditions_rename)ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)
 ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename)old
 ltac:(pose proof(m _ zs)as s;cbn[rename_formula]in s;rewrite ArithmeticBinaryConstructors.binary_rename in s;exact s)
 ltac:(pose proof(m _ eqA)as s;cbn[rename_formula]in s;rewrite ArithmeticBinaryConstructors.binary_rename in s;exact s)
 ltac:(lift m sh fact_rename)decl ltac:(fee m sy)ltac:(fee m au)).
 exact(spread _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m go).
Qed.

Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ret:=ArithmeticDevelopedEnclosingPayment.returned. Local Abbreviation space:=ArithmeticFusedExposedCalleeRow.space.
Local Abbreviation budget:=ArithmeticDevelopedEnclosingOperandTyping.budget. Local Abbreviation ih0:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Lemma from_budget G O Q P (cash:derives G(space(budget O Q)P)):
 derives G(And(Le(it 306(reserve O Q))(syntax_bound P))(Le(it 306(reserve O Q))(normal_bound P))).
Proof.
 assert(s:derives G(Le(reserve O Q)(budget O Q))).
 {unfold reserve,budget,sum;cbn[fold_right];apply ArithmeticAdditionOrder.monotone;
 [unfold ArithmeticFusedSymbolicDeclarationRead.room;ArithmeticFusedZeroSelection.pick|apply ArithmeticAdditionOrder.right_monotone,zero]. }
 pose(h:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 306 G _ _ s)(ArithmeticTermTowerBounds.height_monotone 306 640 ltac:(lia) G _)).
 apply and_intro;[exact(transitive _ _ _ _ h(and_left _ _ _ cash))|exact(transitive _ _ _ _ h(and_right _ _ _ cash))].
Qed.
(** The retained subject graph chooses the same literal body t that its
    destination declaration records as normal. Quote it at cutoff one in
    the same payer as the two classifier components. *)
Theorem at_subject G O Q P H n z a L t L0 t0 raised Z (v:=reserve O Q)
 (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))(mh:derives G(conditions H))
 (nz:derives G(nf O n z))(na:derives G(nf O(Succ n)a))(old:derives G(nf O(Succ(Succ n))t0))(dest:derives G(nf H(Succ n)t))
 (hist0:derives G(hist Q Zero z a L t L0 t0 raised))(sy:derives G(Le(it 306 v)(syntax_bound P)))(au:derives G(Le(it 306 v)(normal_bound P)))
 (go:forall J f d,mv G J f->derives J(row(rename_parameters f P)(Succ(rn f n))(Succ Zero)(rn f raised)(rn f t0)(rn f t)d(rn f t))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(shifted:=and_left _ _ _ (and_right _ _ _ hist0)).
 pose(known:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ hist0))).
 assert(sm:derives G(Le(normal_bound O)v))by(unfold v,reserve;ArithmeticFusedZeroSelection.pick).
 pose(bn:=transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal[Succ n;a]0 na)sm).
 pose(bt:=transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Normal[Succ(Succ n);t0]1 old)sm).
 assert(br:derives G(Le raised v))by(eapply transitive;[exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Shift[Zero;z;raised]2 shifted))|unfold v,reserve;ArithmeticFusedZeroSelection.pick]).
 eapply(at_scopes G O Q n z raised a t0 Z mo mq nz na old shifted);intros J f move _ sr _ st.
 eapply(at_raw J(rename_parameters f H)(rename_parameters f Q)(rename_parameters f P)(rn f v)(Succ(rn f n))(Succ Zero)(rn f raised)(rn f t)(rn f t0)_
 ltac:(lift move mh conditions_rename)ltac:(lift move mq conditions_rename)ltac:(lift move mp conditions_rename)ltac:(lift move dest ArithmeticHereditaryNormalSyntax.normal_rename)
 ltac:(lift move known fact_rename)sr st(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _))(move _ bn)(move _ br)(move _ bt)ltac:(fee move sy)ltac:(fee move au)).
 intros K g d more sub;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in sub;cbn[rename_term]in sub;repeat rewrite rename_term_comp in sub.
 exact(go K _ d(join _ _ _ _ _ move more)sub).
Qed.
Definition paid_route G O Q P n D ann z a U L t K Z:=forall J f L0 t0 raised K0 ca ia cb ib d e h,mv G J f->
 derives J(hist(rename_parameters f Q)Zero(rn f z)(rn f a)(rn f L)(rn f t)L0 t0 raised)->
 derives J(ls(rename_parameters f O)(Succ(rn f n))(xt(rn f D)(rn f ann))L0 t0(rn f U)K0 ca ia cb ib)->
 derives J(raw(rename_parameters f O)Shift[Zero;rn f L;L0])->derives J(raw(rename_parameters f O)Shift[Succ Zero;rn f K;K0])->
 derives J(row(rename_parameters f P)(rn f n)Zero(rn f z)L0(rn f L)d(rn f L))->
 derives J(row(rename_parameters f P)(Succ(rn f n))(Succ Zero)raised K0(rn f K)e(rn f K))->
 derives J(row(rename_parameters f P)(Succ(rn f n))(Succ Zero)raised t0(rn f t)h(rn f t))->derives J(rename_formula f Z).

Local Lemma enrich G O Q P H n D ann z a U L t K Z (mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))(mh:derives G(conditions H))
 (nz:derives G(nf O n z))(na:derives G(nf O(Succ n)a))(dest:derives G(nf H(Succ n)t))(cash:derives G(space(budget O Q)P))
 (go:paid_route G O Q P n D ann z a U L t K Z):route G O Q P n D ann z a U L t K Z.
Proof.
 intros J f L0 t0 raised K0 ca ia cb ib d e m h decl l r lr rr.
 pose(c:=from_budget G O Q P cash).
 eapply(at_subject J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rename_parameters f H)(rn f n)(rn f z)(rn f a)(rn f L)(rn f t)L0 t0 raised _
 ltac:(lift m mo conditions_rename)ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)ltac:(lift m mh conditions_rename)
 ltac:(lift m nz ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(lift m na ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(field decl)ltac:(lift m dest ArithmeticHereditaryNormalSyntax.normal_rename)h
 ltac:(fee m (and_left _ _ _ c))ltac:(fee m (and_right _ _ _ c))).
 intros Y g u more receipt;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ h)as src;rewrite ArithmeticFusedRetainedLambda.fields_ren in src;change(syntax_bound(rename_parameters f Q))with(rn f(syntax_bound Q))in src;
 change(syntax_table(rename_parameters f Q))with(rn f(syntax_table Q))in src;repeat rewrite rename_term_comp in src.
 pose proof(more _ decl)as typ;rewrite ArithmeticFusedLambdaComponents.fields_ren,ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticBinaryConstructors.binary_rename in typ;cbn[rename_term]in typ;repeat rewrite rename_term_comp in typ.
 pose proof(more _ l)as left0;rewrite fact_rename in left0;cbn[map]in left0;change(syntax_bound(rename_parameters f O))with(rn f(syntax_bound O))in left0;change(syntax_table(rename_parameters f O))with(rn f(syntax_table O))in left0;cbn[rename_term]in left0;repeat rewrite rename_term_comp in left0.
 pose proof(more _ r)as right0;rewrite fact_rename in right0;cbn[map]in right0;change(syntax_bound(rename_parameters f O))with(rn f(syntax_bound O))in right0;change(syntax_table(rename_parameters f O))with(rn f(syntax_table O))in right0;cbn[rename_term]in right0;repeat rewrite rename_term_comp in right0.
 pose proof(more _ lr)as p1;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp in p1;cbn[rename_term]in p1;repeat rewrite rename_term_comp in p1.
 pose proof(more _ rr)as p2;rewrite ArithmeticCapturedBinderRows.row_ren,ArithmeticCapturedBetaEndpoint.model_comp in p2;cbn[rename_term]in p2;repeat rewrite rename_term_comp in p2.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in receipt;repeat rewrite rename_term_comp in receipt.
 exact(go Y _ (rn g L0)(rn g t0)(rn g raised)(rn g K0)(rn g ca)(rn g ia)(rn g cb)(rn g ib)(rn g d)(rn g e)u(join _ _ _ _ _ m more)src typ left0 right0 p1 p2 receipt).
Qed.
Definition result G O Q P n D ann c a C z V A Z:=forall J f U B ca ia cb ib raw0 h script L t H K da di db dj,
 mv G J f->derives J(parts(rename_parameters f O)(Succ(rn f n))(xt(rn f D)(rn f ann))(vt(rn f c))(rn f a)(rn f C)U B ca ia cb ib raw0 h script)->
 derives J(Eq(rn f V)(lam L t))->derives J(conditions H)->derives J(ls H(rn f n)(rn f D)L t(rn f A)K da di db dj)->
 paid_route J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rn f n)(rn f D)(rn f ann)(rn f z)(rn f a)U L t K(rename_formula f Z).
(** Both registrations and the settled return determine the original body
    typing. Use the same return induction and payer as operand typing. *)
Theorem at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A b V e Z
 (M:=obs X)(body:=app(vt c)a)(mm:derives G(conditions M))(mo:derives G(conditions O))(mq:derives G(conditions Q))(mp:derives G(conditions P))
 (ko:derives G(inc K O))(lo:derives G(inc L O))(so:derives G(inc M O))(pn:derives G(inc P N))(cash:derives G(space(budget O Q)P))
 (inner:derives G(orig X n D fn x C r))(outer:derives G(orig X n D(app fn x)z T o))
 (prev:derives G(ret K L n D x C r a0 b0 i0 j0 g0 w0 h0 endpoint))(head:derives G(Eq endpoint(lam ann body)))
 (shape:derives G(Eq z(lam A b)))(hit:derives G(raw Q Natural[c;Zero]))(kid:derives G(row Q n Zero z a V e V))
 (ih:derives G(ih0 P N(o 9)))(lv:derives G(lambda V))
 (go:result G O Q P n D ann c a(o 1)z V A Z):derives G Z.
Proof.
 pose(binder:=ArithmeticDevelopedEnclosingOperator.at_binder G X K L O n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann body
 mm mo ko lo so inner outer prev head).
 pose(dom:=symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ binder))).
 pose(form:=and_right _ _ _ (and_right _ _ _ binder)).
 pose(src:=ArithmeticDevelopedEnclosingVariablePayment.at_argument G X n D fn x z C T r o mm inner outer).
 pose(sib:=and_left _ _ _ (ArithmeticDevelopedSignedEnclosingReturn.input_up G M O n D z(o 0)(o 2)(o 3)so src)).
 assert(zt:derives G(typed O n D z ann)).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ sib)];eqs|exact(and_right _ _ _ sib)]. }
 pose(norm:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ form))).
 pose(na:=ArithmeticFusedZeroHead.second G O ArithmeticBinaryConstructors.AppNode(Succ n)(vt c)a mo norm).
 pose(qcash:=from_budget _ _ _ _ cash).
 eapply(ArithmeticDevelopedEnclosingNestedBinder.at_site G X K L O Q P N n D fn x z C T r o a0 b0 i0 j0 g0 w0 h0 endpoint ann c a A b V e Z
 mm mo mq mp ko lo so pn cash inner outer prev head shape hit kid ih lv).
 intros J f U B ca ia cb ib raw0 h script L1 t H K1 da di db dj more previous endpoint0 _ hist0 mh pieces literal _ _ _.
 pose(q0:=ltac:(lift more mq conditions_rename):derives J(conditions(rename_parameters f Q))).
 pose(o0:=ltac:(lift more mo conditions_rename):derives J(conditions(rename_parameters f O))).
 pose(z0:=ltac:(lift more zt ArithmeticFusedCompactVariableOrigin.typed_ren):derives J(typed(rename_parameters f O)(rn f n)(rn f D)(rn f z)(rn f ann))).
 rewrite ArithmeticBinaryConstructors.binary_rename in previous.
 pose(shift0:=at_shift J(rename_parameters f O)(rename_parameters f Q)(rn f n)(rn f D)(rn f ann)(rn f z)(rn f A)(rn f b)(rn f c)U B o0 q0 z0 literal
 ltac:(lift more hit fact_rename)(and_left _ _ _ previous)).
 eapply(at_source J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)(rn f n)(rn f D)(rn f ann)(rn f z)(rn f a)U(rn f A)(rn f b)L1 t K1 _
 o0 q0 ltac:(lift more mp conditions_rename)(and_right _ _ _ z0)
 (and_intro _ _ _ (and_left _ _ _ (and_right _ _ _ previous))ltac:(lift more na ArithmeticHereditaryNormalSyntax.normal_rename))
 literal(and_left _ _ _ pieces)shift0 hist0).
 - fee more (and_left _ _ _ qcash). - fee more (and_right _ _ _ qcash).
 - eapply(enrich J(rename_parameters f O)(rename_parameters f Q)(rename_parameters f P)H(rn f n)(rn f D)(rn f ann)(rn f z)(rn f a)U L1 t K1 _ o0 q0
   ltac:(lift more mp conditions_rename)mh(and_right _ _ _ z0)ltac:(lift more na ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(field pieces)).
   + pose proof(more _ cash)as h1;rewrite ArithmeticFusedExposedCalleeRow.space_ren,ArithmeticDevelopedEnclosingOperandTyping.budget_ren in h1;exact h1.
   + exact(go J f U B ca ia cb ib raw0 h script L1 t H K1 da di db dj more previous endpoint0 mh pieces).
Qed.
End ArithmeticDevelopedEnclosingBinderComponents.
Print Assumptions ArithmeticDevelopedEnclosingBinderComponents.at_cutoff.
Print Assumptions ArithmeticDevelopedEnclosingBinderComponents.at_scopes.
Print Assumptions ArithmeticDevelopedEnclosingBinderComponents.at_pair.
Print Assumptions ArithmeticDevelopedEnclosingBinderComponents.at_shift.
Print Assumptions ArithmeticDevelopedEnclosingBinderComponents.at_source.
Print Assumptions ArithmeticDevelopedEnclosingBinderComponents.at_raw.
Print Assumptions ArithmeticDevelopedEnclosingBinderComponents.at_subject.
Print Assumptions ArithmeticDevelopedEnclosingBinderComponents.at_site.
