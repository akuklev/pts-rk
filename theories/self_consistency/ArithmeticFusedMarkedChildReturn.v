(** Use the five original normalized child judgments at a captured
    application. Its returned function supplies the callee's normal body,
    and the actual other child supplies the typed operand in this context. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticFusedCompactVariableOrigin ArithmeticFusedMarkedNormalReturn ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedMarkedOperandHistory ArithmeticFusedHigherReturnCost ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedZeroSelection ArithmeticScopeCarrier
 ArithmeticNormalCallBounds ArithmeticTermTowerBounds ArithmeticNeutralLiteralEndpoint ArithmeticTypedLambdaBody ArithmeticFusedZeroHead ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticTypedSourcePackets ArithmeticSourceBinderOffsets ArithmeticFusedOuterSourceSelect ArithmeticProjectedRawInput
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct ArithmeticGreedyBetaInterfaces ArithmeticParallelPassObservation.
Module ArithmeticFusedMarkedChildReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField.
Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Abbreviation children:=ArithmeticNeutralLiteralEndpoint.smaller. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation input:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Abbreviation val:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation pass:=ArithmeticParallelPassObservation.frame.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation returned:=ArithmeticFusedMarkedNormalReturn.returned.
Local Abbreviation domcode c:=(ArithmeticGreedyBetaInterfaces.domain_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation codcode c:=(ArithmeticGreedyBetaInterfaces.body_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Opaque iterate.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].

Definition width S N:=sum [S;N;ArithmeticScopeCarrier.scope_limit(Add N S);ArithmeticNormalCallBounds.both_head(Add N S)(Add N S)].
Lemma width_sub S N f:subst_term f(width S N)=width(subst_term f S)(subst_term f N).
Proof. unfold width,sum;cbn [fold_right subst_term];rewrite ArithmeticScopeCarrier.scope_limit_subst,ArithmeticNormalCallBounds.both_subst;reflexivity. Qed.
Lemma scope_cost G P N v (paid:derives G(room N v))(bs:derives G(Le(syntax_bound P)v))(bn:derives G(Le(normal_bound P)v)):
 derives G(covers N P).
Proof.
 pose (s:=fun i=>match i with 0=>syntax_bound P|1=>normal_bound P|_=>Zero end).
 assert (b:forall i,derives G(Le(s i)v)) by (intros [|[|i]];[exact bs|exact bn|apply zero]).
 pose proof(expression_bound (width (Var 0)(Var 1))G s v b) as bound;rewrite width_sub in bound.
 assert (small:height(width(Var 0)(Var 1))<=10000) by (apply Nat.leb_le;vm_compute;reflexivity).
 pose (fee:=transitive _ _ _ _ bound (height_monotone _ 10000 small G v)).
 apply and_intro;eapply transitive;[exact fee|field paid|exact fee|field paid].
Qed.

Theorem from_children G P N v n D Fop y A C old_type ca i cb j ann t q x endpoint len L idx old new U body F H price terminal dom cod sh root a b count I av bv Z
 (mp:derives G(conditions P))(paid:derives G(room N v))(bs:derives G(Le(syntax_bound P)v))(bn:derives G(Le(normal_bound P)v))
 (kids:derives G(children P n D Fop y A C old_type ca cb))(shape:derives G(Eq Fop(lam ann t)))
 (da:derives G(val P ca i))(db:derives G(val P cb j))(low:derives G(Le i(Succ Zero)))
 (fq:derives G(pass q))(sx:sc G n x)(at0:derives G(pos q n x endpoint len L idx y))(ad:adv G n C x old new)
 (path:prod G n U body F H price old terminal dom cod sh)(ref0:caller G root n D dom cod(pi a b)count I a b av bv)
 (use:returned G n D A t C y ca i cb j a b(domcode ref0)av(codcode ref0)bv Z):derives G Z.
Proof.
 pose (fn:=and_left _ _ _ kids).
 assert (normal:derives G(nf P n(lam ann t))) by (eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ fn)];eqs).
 assert (ft:derives G(ty P n D (lam ann t)(pi A C))) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ fn)];eqs).
 pose (subterms:=ArithmeticFusedZeroHead.children G P ArithmeticBinaryConstructors.LamNode n ann t mp normal).
 pose (open0:=ArithmeticTypedLambdaBody.body G (normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)n D ann t A C
   (normal_model _ _ mp)(and_left _ _ _ subterms)ft).
 pose (body_ty:=and_right _ _ _ open0).
 assert (arg:derives G(input P n D y A ca i)) by (apply and_intro;[field kids|apply and_intro;[field kids|exact da]]).
 assert (src:derives G(work true P n D A t C cb)) by
   (apply and_intro;[field kids|apply and_intro;[exact (and_right _ _ _ subterms)|exact body_ty]]).
 pose (mn:=and_left _ _ _ paid). pose (space:=scope_cost G P N v paid bs bn).
 pose (scope0:=ArithmeticFusedMarkedCallerReturn.source_scope G P N).
 exact (ArithmeticFusedMarkedNormalReturn.at_position G P N v n D A t C y ca i cb j q x endpoint len L idx old new U body F H price
   terminal dom cod sh root a b count I av bv Z mp paid bs bn arg low src db
   (scope0 n D y A mp mn space (and_left _ _ _ (and_left _ _ _ arg)))
   (scope0 (Succ n)(xt D A)t C mp mn space body_ty)
   (scope0 (Succ n)(xt D A)C(unary TSort cb) mp mn space (and_left _ _ _ (and_left _ _ _ src))) fq sx at0 ad path ref0 use).
Qed.
End ArithmeticFusedMarkedChildReturn.
Print Assumptions ArithmeticFusedMarkedChildReturn.scope_cost.
Print Assumptions ArithmeticFusedMarkedChildReturn.from_children.
