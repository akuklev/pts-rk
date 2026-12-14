(** Compare the two actual classifier heads across one operand development.
    The first script constructs the source head. Both sets of component reads
    stay in the checkers that accepted the corresponding parent scripts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticFusedReturnedProductHead ArithmeticFusedFixedHeadRead ArithmeticFusedCalleeReturnedScripts
 ArithmeticFusedSymbolicClassifierHead ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicDevelopedHead
 ArithmeticFusedSymbolicFiringProduct ArithmeticBinaryConstructors ArithmeticStandardChainSyntax.
Module ArithmeticFusedMovingProductHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pi:=(binary TPi). Local Abbreviation packet:=ArithmeticFusedCalleeReturnedScripts.packet.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation site:=ArithmeticFusedSymbolicResidualProduct.exposed.
Import ArithmeticFusedSymbolicResidualProduct.ArithmeticFusedSymbolicResidualProduct EAProofTactics.TransportLift.
Definition paired Q M G n old new a b d k (e:site G n old new a b d):=And
 (packet Q n(left _ _ _ _ _ _ _ e)(right _ _ _ _ _ _ _ e)a b(source_count _ _ _ _ _ _ _ e)d)
 (packet M n(left_after _ _ _ _ _ _ _ e)(right_after _ _ _ _ _ _ _ e)a b(actual_count _ _ _ _ _ _ _ e)k).
Lemma at_site G Q M n old new a b d k (mq:derives G(conditions Q))(mm:derives G(conditions M))
 (r0:derives G(read Q n old d(pi a b)))(r1:derives G(read M n new k(pi a b)))(e:site G n old new a b d):
 derives G(paired Q M G n old new a b d k e).
Proof.
 unfold paired;apply and_intro;[|exact(ArithmeticFusedFixedHeadRead.at_head G M n old new a b d k a b mm e r1)].
 destruct e as [W N P Z R T H S0 ch L U ct i j pr edge le ri l1 u1 ct1 residual fee left_edge right_edge].
 eapply(ArithmeticFusedFixedHeadRead.at_path G Q W R N T P H n old ct L U d a b mq
 (ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ ch)(ArithmeticStandardChainSyntax.normal _ _ _ _ _ _ _ _ _ ch)
 (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ ch)edge r0).
Qed.
Definition route G Q M n old new a b d k X:=forall J f (e:site J(rn f n)(rn f old)(rn f new)(rn f a)(rn f b)(rn f d)),
 mv G J f->derives J(paired(rename_parameters f Q)(rename_parameters f M)J(rn f n)(rn f old)(rn f new)(rn f a)(rn f b)(rn f d)(rn f k)e)->
 derives J(rename_formula f X).
Theorem across G Q M n B y old new a b d k X (mq:derives G(conditions Q))(mm:derives G(conditions M))
 (r0:derives G(read Q n old d(pi a b)))(r1:derives G(read M n new k(pi a b)))(ad:adv G n B y old new)(go:route G Q M n old new a b d k X):derives G X.
Proof.
 eapply(ArithmeticFusedReturnedProductHead.from_read G Q n old d a b X mq r0).
 intros J f W N P Z R T H S0 L U ct i j m ch cost edge sl sr _.
 pose(h:=ArithmeticFusedSymbolicClassifierHead.Head J(rn f n)(rn f old)(rn f a)(rn f b)(rn f d)W N P Z R T H S0 ch L U ct i j cost edge sl sr).
 pose(dev:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m ad).
 eapply(ArithmeticFusedSymbolicResidualProduct.selected ArithmeticFusedSymbolicDevelopedHead.single J(rn f n)(rn f B)(rn f y)(rn f old)(rn f new)(rn f a)(rn f b)(rn f d)_ dev h).
 intros K g more e;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in e.
 pose(fg:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 eapply(go K fg e both).
 pose proof(both _ r0)as l;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in l.
 pose proof(both _ r1)as r;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in r.
 exact(at_site _ _ _ _ _ _ _ _ _ _ ltac:(lift both mq conditions_rename)ltac:(lift both mm conditions_rename)l r e).
Qed.
End ArithmeticFusedMovingProductHead.
Print Assumptions ArithmeticFusedMovingProductHead.across.
