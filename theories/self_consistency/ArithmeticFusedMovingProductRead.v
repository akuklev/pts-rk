(** Transport a single paid classifier read through a development. The
    successor certificate costs at most the predecessor's script; both
    component reads at each head use the same fixed checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticFusedMovingProductHead ArithmeticFusedPaidReadReturn
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicResidualProduct ArithmeticFusedSymbolicFiringProduct ArithmeticDevelopedReadbackSupply
 ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticBinaryConstructors ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationSquarePrice.
Module ArithmeticFusedMovingProductRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation pi:=(binary TPi). Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation site:=ArithmeticFusedSymbolicResidualProduct.exposed.
Local Abbreviation paired:=ArithmeticFusedMovingProductHead.paired. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Opaque iterate.
Local Ltac funds m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.

Lemma diminished G M w n B y old new d z X (mm:derives G(conditions M))(r:derives G(read M n old d z))(ad:adv G n B y old new)
 (nn:derives G(Le n w))(nt:derives G(Le new w))(dd:derives G(Le d w))(zz:derives G(Le z w))
 (bs:derives G(Le(iterate 164 w)(syntax_bound M)))(bn:derives G(Le(iterate 164 w)(normal_bound M)))
 (go:forall J f k,mv G J f->derives J(Le k(rn f d))->derives J(read(rename_parameters f M)(rn f n)(rn f new)k(rn f z))->derives J(rename_formula f X)):
 derives G X.
Proof.
 destruct ad as [V0 T0 mt sub W R H mr mh step sc0 sc1].
 eapply(ArithmeticDevelopedReadbackSupply.forward G M true n old d z new W W R H X mm r mr mh(or_right _ _ _ step)).
 intros J f Q k m mq _ bound after.
 apply(go J f k m bound).
 exact(ArithmeticFusedPaidReadReturn.recover J Q(rename_parameters f M)(rn f w)(rn f n)(rn f new)k(rn f z)mq
 ltac:(lift m mm conditions_rename)ltac:(funds m bs)ltac:(funds m bn)(m _ nn)(m _ nt)(transitive _ _ _ _ bound(m _ dd))(m _ zz)after).
Qed.
Definition route G M n old new a b d X:=forall J f k(e:site J(rn f n)(rn f old)(rn f new)(rn f a)(rn f b)(rn f d)),
 mv G J f->derives J(Le k(rn f d))->derives J(read(rename_parameters f M)(rn f n)(rn f new)k(pi(rn f a)(rn f b)))->
 derives J(paired(rename_parameters f M)(rename_parameters f M)J(rn f n)(rn f old)(rn f new)(rn f a)(rn f b)(rn f d)k e)->derives J(rename_formula f X).
Theorem from_one G M w n B y old new d a b X (mm:derives G(conditions M))(r:derives G(read M n old d(pi a b)))(ad:adv G n B y old new)
 (nn:derives G(Le n w))(nt:derives G(Le new w))(dd:derives G(Le d w))(zz:derives G(Le(pi a b)w))
 (bs:derives G(Le(iterate 164 w)(syntax_bound M)))(bn:derives G(Le(iterate 164 w)(normal_bound M)))
 (go:route G M n old new a b d X):derives G X.
Proof.
 eapply(diminished G M w n B y old new d(pi a b)X mm r ad nn nt dd zz bs bn).
 intros J f k m bound next;rewrite ArithmeticBinaryConstructors.binary_rename in next.
 pose(M1:=rename_parameters f M). pose(mm1:=ltac:(lift m mm conditions_rename):derives J(conditions M1)).
 pose proof(m _ r)as first;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in first.
 eapply(ArithmeticFusedMovingProductHead.across J M1 M1(rn f n)(rn f B)(rn f y)(rn f old)(rn f new)(rn f a)(rn f b)(rn f d)k _ mm1 mm1 first next
 (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m ad)).
 intros K g e more both;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun i=>g(f i)). pose(shift:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(more _ bound)as cap;cbn[rename_formula]in cap;rewrite rename_term_comp in cap.
 pose proof(more _ next)as rd;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in rd.
 unfold M1 in both;rewrite ArithmeticCapturedBetaEndpoint.model_comp in both.
 generalize dependent e;rewrite !rename_term_comp;intros e both.
 exact(go K fg(rn g k)e shift cap rd both).
Qed.
End ArithmeticFusedMovingProductRead.
Print Assumptions ArithmeticFusedMovingProductRead.from_one.
