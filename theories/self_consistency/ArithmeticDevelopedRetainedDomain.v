(** At the captured depth, recover the caller's actual product as a
    weakening of the physical callee's product, at the selected index.
    The two raw substitutions into these components recover the physical
    annotation and codomain even when the selected index is nonzero. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticShiftCancellation ArithmeticDomainSyntax ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticTypedSourcePackets
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticTypedOffsetPrefix ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSelected
 ArithmeticFusedPathDeclarationSelectedSpine ArithmeticFusedPathDeclarationAllocation ArithmeticDevelopedDomainGap ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedRetainedDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation hit:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar).
Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation observed:=ArithmeticDevelopedDomainGap.observed.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Theorem at_caller G Q F T A v r p q root s D C V0 P R W B d N E fn x U o c ann cod result
 (X:=ArithmeticSelectedStampWitness.Settings(dst F T A)P R W B)
 (base:basis G Q F T A(wide v)v r p q root s D C)(point:derives G(hit Q F r(s 0)(s 2)(s 1)D(s 3)V0))
 (mx:derives G(ready X))(ctx:derives G(pre(ArithmeticSelectedStampWitness.prefixes X)(Succ(s 0))(s 1)d E))(depth:derives G(Eq(Add(Succ(s 0))d)N))
 (origin:derives G(orig X N E fn x U o))(head:derives G(Eq fn(var c)))(selected:derives G(num(obs X)c(Add(s 2)d)))
 (root0:derives G(Eq d Zero))(product:derives G(Eq V0(pi ann cod)))(go:observed G(s 2)ann cod(o 0)(o 1)result):derives G result.
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationHead.ready base);pose(live:=ArithmeticFusedPathDeclarationHead.physical base).
 pose(st:=and_left _ _ _ live).
 pose(sub0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(cut:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]0 sub0)).
 pose(fit:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ rd cut)).
 pose(scope:=ArithmeticFusedPathDeclarationSelected.scope_root _ _ _ _ _ _ _ rd).
 pose(machine:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rd)))).
 pose(prefix:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mx)))).
 eapply(ArithmeticFusedPathDeclarationSelectedSpine.through G Q F T A v r p q root s D C V0 P R W B d N E fn x U o c result base point mx ctx depth origin head selected).
 intros J f Y more declared sorted upper lower old.
 pose(local0:=ArithmeticDevelopedDomainGap.identity J(rf f(ArithmeticSelectedStampWitness.prefixes X))(rn f d)Y(pi(rn f(o 0))(rn f(o 1)))
 ltac:(lift more prefix ArithmeticTypingOffsetSetup.conditions_rename)(more _ root0)old).
 pose proof(more _ product)as prod;cbn[rename_formula]in prod;rewrite ArithmeticBinaryConstructors.binary_rename in prod.
 pose(top:=symmetry _ _ _ local0).
 assert(lo:derives J(off(rf f F)Zero(rn f(s 2))(rn f(r 3))(pi(rn f ann)(rn f cod))))by(eapply ArithmeticFactTransport.transport;[|exact lower];eqs).
 assert(hi:derives J(off(rf f F)Zero(Succ(rn f(s 2)))(rn f(r 3))(pi(rn f(o 0))(rn f(o 1)))))by(eapply ArithmeticFactTransport.transport;[|exact upper];eqs).
 eapply(ArithmeticDevelopedDomainGap.adjacent J(rf f F)(rn f(r 0))(rn f(s 2))(rn f(r 3))(rn f ann)(rn f cod)(rn f(o 0))(rn f(o 1))_);
 [lift more machine ArithmeticTypingOffsetSetup.conditions_rename|exact(more _ fit)|lift more scope ArithmeticTypingOffsetOrigin.type_scope_rename|exact lo|exact hi|].
 intros K g C0 H ext syntax children;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 unfold ArithmeticDevelopedDomainGap.parts in children;rewrite !rename_term_comp in children.
 exact(go K _ C0 H(ArithmeticSourceStageSelection.compose _ _ _ _ _ more ext)syntax children).
Qed.
End ArithmeticDevelopedRetainedDomain.
Print Assumptions ArithmeticDevelopedRetainedDomain.at_caller.
