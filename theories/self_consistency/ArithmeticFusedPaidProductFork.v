(** Forward the counted read of an original dependent occurrence along the
    Standard path induced by its classifier read, at the literal raw target
    of substitution in that classifier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets
 ArithmeticProjectedRawInput ArithmeticFusedCountedObserver ArithmeticFusedPricedInterchange ArithmeticFusedNormalFork ArithmeticFusedFixedStandardRead
 ArithmeticFusedPathDeclarationReadCut ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticBoundedClauseSyntax.
Module ArithmeticFusedPaidProductFork.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation receipt:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation observed:=ArithmeticFusedPricedInterchange.observed.
Local Abbreviation packet:=ArithmeticFusedCountedObserver.packet. Local Abbreviation raw W R k u t y:=(fact R(Succ W)Substitute[k;u;t;y]).
Local Ltac tower m h:=let a:=fresh in pose proof(m _ h)as a;cbn[rename_formula]in a;rewrite iterate_rename in a;exact a.
Local Opaque iterate.
Lemma named G Q M v n k u t h T I R I1 R1 old y L c z
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(cut:derives G(Le k n))(su:sc G n u)(sy:sc G n y)
 (rr:derives G(read Q(Succ n)t h T))(mo:derives G(model I R(Succ I)))(sub:derives G(raw I R k u t old))
 (my:derives G(model I1 R1(Succ I1)))(out:derives G(raw I1 R1 k u T y))(paid:derives G(packet L n old c z))
 (cost:derives G(Le c(iterate 1650 v)))(bounds:derives G(ArithmeticFusedFixedStandardRead.fields(iterate 1650 v)n old h z h y))
 (bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(bn:derives G(Le(iterate 2352 v)(normal_bound M))):derives G(receipt M(iterate 2352 v)n y z).
Proof.
 eapply(ArithmeticFusedPathDeclarationReadCut.named G Q n k u t h T I R I1 R1 old y _ mq cut rr su mo sub my out).
 intros J f A B C D RT NT HT ST j move models price path.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,iterate_rename.
 pose proof(move _ bounds)as sz;rewrite ArithmeticFusedFixedStandardRead.fields_ren,iterate_rename in sz.
 eapply(ArithmeticFusedNormalFork.along J(rename_parameters f M)(rn f v)(rn f L)A B C D RT NT HT ST(rn f n)(rn f old)(rn f c)(rn f z)j(rn f y));
 [lift move mm conditions_rename|lift move paid ArithmeticFusedCountedObserver.packet_ren|exact models|exact path|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sy)| |tower move bs|tower move bn].
 unfold ArithmeticFusedFixedStandardRead.fields.
 pose proof(move _ cost)as cc;cbn[rename_formula]in cc;rewrite iterate_rename in cc.
 apply and_intro;[exact(and_left _ _ _ sz)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ sz))|apply and_intro;[exact cc|]]].
 pose(tail0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ sz))).
 apply and_intro;[exact(and_left _ _ _ tail0)|apply and_intro;[eapply transitive;[exact price|exact(and_left _ _ _ (and_right _ _ _ tail0))]|exact(and_right _ _ _ (and_right _ _ _ tail0))]].
Qed.
Theorem from_occurrence G Q M v n k u t h T I R I1 R1 old y z
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(cut:derives G(Le k n))(su:sc G n u)(sy:sc G n y)
 (rr:derives G(read Q(Succ n)t h T))(mo:derives G(model I R(Succ I)))(sub:derives G(raw I R k u t old))
 (my:derives G(model I1 R1(Succ I1)))(out:derives G(raw I1 R1 k u T y))
 (bounds:derives G(ArithmeticFusedFixedStandardRead.fields(iterate 1650 v)n old h z h y))
 (bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(bn:derives G(Le(iterate 2352 v)(normal_bound M))):
 observed G v n old z(receipt M(iterate 2352 v)n y z).
Proof.
 intros J f B c move price paid;rewrite ArithmeticFusedFixedStandardRead.receipt_ren,iterate_rename.
 eapply(named J(rename_parameters f Q)(rename_parameters f M)(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f h)(rn f T)(rn f I)(rn f R)(rn f I1)(rn f R1)(rn f old)(rn f y)B c(rn f z));
 [lift move mq conditions_rename|lift move mm conditions_rename|exact(move _ cut)|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move su)|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move sy)|
 lift move rr ArithmeticTypedSourcePackets.read_rename|lift move mo model_rename|lift move sub fact_rename|lift move my model_rename|lift move out fact_rename|exact paid|exact price| |tower move bs|tower move bn].
 pose proof(move _ bounds)as sz;rewrite ArithmeticFusedFixedStandardRead.fields_ren,iterate_rename in sz;exact sz.
Qed.
End ArithmeticFusedPaidProductFork.
Print Assumptions ArithmeticFusedPaidProductFork.from_occurrence.
