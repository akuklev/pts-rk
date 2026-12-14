(** Read the other endpoint of a counted fork in a fixed checker. A fresh
    identity prefix starts at that endpoint. The compact suffix count is
    priced before the final read is constructed. *)
From Stdlib Require Import Lists.List Lia.
From Ltac2 Require Import Ltac2.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticFusedOuterRootPriceArithmetic ArithmeticFusedScalarRead
 ArithmeticFusedCompressedRead ArithmeticFusedFixedStandardRead ArithmeticFusedCountedObserver ArithmeticFusedZeroSelection ArithmeticFusedSymbolicReadSubstitution
 ArithmeticElementaryForwardSyntax ArithmeticForwardState ArithmeticReadbackCommonChain ArithmeticStandardChainSyntax ArithmeticStandardChainTransport
 ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardIdentity ArithmeticSeededGreedyReadback ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticModelCarrier ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticBoundedDigits.
Set Default Proof Mode "Classic".
Module ArithmeticFusedNormalFork.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation cm:=ArithmeticStandardChainSyntax.common. Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain. Local Abbreviation path:=ArithmeticStandardProgram.fact.
Local Abbreviation packet:=ArithmeticFusedCountedObserver.packet. Local Abbreviation co:=ArithmeticReadbackCommonChain.result.
Local Abbreviation normal N W n z:=(ArithmeticNormalizedFacts.fact N(Succ W)ArithmeticNormalizedProgram.Normal[n;z]).
Local Abbreviation scope R W n t:=(fact R(Succ W)Scope[n;t]). Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation receipt:=ArithmeticFusedFixedStandardRead.receipt. Local Abbreviation fields:=ArithmeticFusedFixedStandardRead.fields.
Local Abbreviation start:=ArithmeticSeededGreedyReadback.start.
Local Ltac tower m h:=let a:=fresh in pose proof(m _ h)as a;cbn[rename_formula]in a;rewrite iterate_rename in a;exact a.
Local Opaque iterate.
Definition slots W R N H S n t c z j u k:=nth k[W;R;N;H;S;n;t;c;z;j;u]Zero.
Definition source W R N H S k:=nth k[W;W;W;W;R;N;H;S]Zero.
Lemma price G (f:nat->term) v (nn:derives G(Le(f 5)(iterate 1650 v)))(term_size:derives G(Le(f 6)(iterate 1650 v)))
 (cc:derives G(Le(f 7)(iterate 1650 v)))(zz:derives G(Le(f 8)(iterate 1650 v)))(uu:derives G(Le(f 10)(iterate 1650 v))):
 derives G(Le(ArithmeticFusedCompressedRead.price f Zero)(iterate 1800 v)).
Proof.
 ltac2:(ArithmeticFusedOuterRootPriceArithmetic.pay constr:(G) constr:(v) constr:(ArithmeticFusedCompressedRead.price f Zero) constr:(1800)
 [(constr:(f 5),constr:(1650),constr:(nn));(constr:(f 6),constr:(1650),constr:(term_size));(constr:(f 7),constr:(1650),constr:(cc));
  (constr:(f 8),constr:(1650),constr:(zz));(constr:(f 10),constr:(1650),constr:(uu))]).
Qed.
Lemma point G M v W R N H S n t c z j u
 (mm:derives G(conditions M))(m:derives G(cm W R N H S))(st:derives G(scope R W n t))(su:derives G(scope R W n u))
 (to_z:derives G(path W S n t c z))(to_u:derives G(path W S n t j u))(id0:derives G(path W S n u Zero u))(nf:derives G(normal N W n z))
 (size:derives G(fields(iterate 1650 v)n t c z j u))(bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(ba:derives G(Le(iterate 2352 v)(normal_bound M))):
 derives G(receipt M(iterate 2352 v)n u z).
Proof.
 pose(f:=slots W R N H S n t c z j u). pose(p:=source W R N H S).
 assert(inp:derives G(ArithmeticElementaryForwardSyntax.inputs f)).
 {unfold ArithmeticElementaryForwardSyntax.inputs,ArithmeticForwardState.state;repeat first[exact m|exact st|exact su|exact to_z|exact to_u|exact nf|apply and_intro]. }
 assert(begin0:derives G(start p n u Zero u))by(apply and_intro;[exact m|apply and_intro;assumption]).
 pose(result:=ArithmeticFusedCompressedRead.append G f p u Zero inp begin0).
 pose(cap:=price G f v ltac:(field size)ltac:(field size)ltac:(field size)ltac:(field size)ltac:(field size)).
 change 2352 with (552+1800);rewrite iterate_add.
 eapply(ArithmeticFusedScalarRead.from_packet G M(iterate 1800 v)(ArithmeticFusedCompressedRead.chart f W u Zero)n u(ArithmeticFusedCompressedRead.price f Zero)z mm result).
 - eapply transitive;[exact(and_left _ _ _ size)|apply height_monotone;lia].
 - eapply transitive;[|apply(height_monotone 1650 1800);lia];field size.
 - exact cap.
 - rewrite <-iterate_add;exact bs.
 - rewrite <-iterate_add;exact ba.
Qed.

Lemma joined G M v W T F P Q A B C D R N H S0 n t c z j u
 (mm:derives G(conditions M))(m:derives G(cm W T F P Q))(st:derives G(scope T W n t))
 (to_z:derives G(path W Q n t c z))(nf:derives G(normal F W n z))
 (branch:derives G(chain A B C D R N H S0))(to_u:derives G(path D S0 n t j u))(scoped:sc G n u)
 (size:derives G(fields(iterate 1650 v)n t c z j u))(bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(ba:derives G(Le(iterate 2352 v)(normal_bound M))):
 derives G(receipt M(iterate 2352 v)n u z).
Proof.
 destruct scoped as [L [Y [my sy]]]. pose(E:=sum[W;A;B;C;D;L;ArithmeticStandardBounds.limit L]).
 eapply(ArithmeticFusedSymbolicReadSubstitution.fresh G E);intros J f U V I X more common.
 pose(e:=rn f E). pose(K:=rename_parameters f M).
 assert(w0:derives J(Le(rn f W)e))by(apply(more(Le W E));unfold E;ArithmeticFusedZeroSelection.pick).
 assert(small:derives J(ArithmeticStandardChainSyntax.covers e(rn f W)(rn f W)(rn f W)(rn f W)))by(repeat first[exact w0|apply and_intro]).
 assert(other:derives J(ArithmeticStandardChainSyntax.covers e(rn f A)(rn f B)(rn f C)(rn f D))).
 {unfold ArithmeticStandardChainSyntax.covers;repeat first[apply and_intro|apply(more(Le A E));unfold E;ArithmeticFusedZeroSelection.pick|
 apply(more(Le B E));unfold E;ArithmeticFusedZeroSelection.pick|apply(more(Le C E));unfold E;ArithmeticFusedZeroSelection.pick|apply(more(Le D E));unfold E;ArithmeticFusedZeroSelection.pick]. }
 assert(idroom:derives J(Le(ArithmeticStandardBounds.limit(rn f L))e)).
 {rewrite <-ArithmeticStandardBounds.limit_rename;apply(more(Le _ E));unfold E;ArithmeticFusedZeroSelection.pick. }
 pose proof(more _ m)as main;rewrite ArithmeticStandardChainSyntax.common_rename in main.
 pose(scope_u:=ArithmeticModelCarrier.original_fact J(rn f L)e(rn f Y)U Scope[rn f n;rn f u] ltac:(apply(more(Le L E));unfold E;ArithmeticFusedZeroSelection.pick)
 ltac:(lift more my model_rename)(ArithmeticStandardChainSyntax.original _ _ _ _ _ _ _ _ _ common)ltac:(lift more sy fact_rename)).
 pose(identity:=ArithmeticStandardIdentity.identity J(rn f L)(rn f Y)e V(Succ e)I e X(rn f n)(rn f u)ltac:(lift more my model_rename)
 (ArithmeticStandardChainSyntax.head _ _ _ _ _ _ _ _ _ common)(ArithmeticStandardChainSyntax.standard _ _ _ _ _ _ _ _ _ common)idroom idroom ltac:(lift more sy fact_rename)).
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,iterate_rename.
 eapply(point J K(rn f v)e U V I X(rn f n)(rn f t)(rn f c)(rn f z)(rn f j)(rn f u));
 [lift more mm conditions_rename|exact common| |exact scope_u| | |exact identity| | |tower more bs|tower more ba].
 - eapply ArithmeticStandardChainTransport.original_fact;[exact main|exact common|exact small|lift more st fact_rename].
 - eapply ArithmeticStandardChainTransport.standard_fact;[exact main|exact common|exact small|lift more to_z ArithmeticStandardProgram.fact_rename].
 - eapply ArithmeticStandardChainTransport.standard_fact;[lift more branch ArithmeticStandardChainSyntax.chain_rename|exact common|exact other|lift more to_u ArithmeticStandardProgram.fact_rename].
 - eapply ArithmeticStandardChainTransport.normal_fact;[exact main|exact common|exact small|lift more nf ArithmeticNormalizedFacts.fact_rename].
 - pose proof(more _ size)as b;rewrite ArithmeticFusedFixedStandardRead.fields_ren,iterate_rename in b;exact b.
Qed.
Lemma from_common G M v W T F P Q A B C D R N H S0 n t h z j u
 (mm:derives G(conditions M))(m:derives G(cm W T F P Q))(read0:derives G(co W T F Q n t h z))
 (branch:derives G(chain A B C D R N H S0))(to_u:derives G(path D S0 n t j u))(su:sc G n u)
 (size:derives G(fields(iterate 1650 v)n t h z j u))(bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(ba:derives G(Le(iterate 2352 v)(normal_bound M))):
 derives G(receipt M(iterate 2352 v)n u z).
Proof.
 eapply ex_elim;[exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ read0)))|].
 match goal with |-derives (?E::?C0) _=>pose(move:=ArithmeticSourceModelWitnesses.under_binder G E);pose(cn:=here C0 E)end.
 pose proof(move _ read0)as old;rewrite ArithmeticReadbackCommonChain.result_rename in old.
 pose proof(move _ size)as sz;rewrite ArithmeticFusedFixedStandardRead.fields_ren,iterate_rename in sz.
 unfold shift_formula;rewrite ArithmeticFusedFixedStandardRead.receipt_ren,iterate_rename.
 eapply(joined _ (rename_parameters S M)(rn S v)(rn S W)(rn S T)(rn S F)(rn S P)(rn S Q)
 (rn S A)(rn S B)(rn S C)(rn S D)(rn S R)(rn S N)(rn S H)(rn S S0)(rn S n)(rn S t)(Var 0)(rn S z)(rn S j)(rn S u));
 [lift move mm conditions_rename|lift move m ArithmeticStandardChainSyntax.common_rename|field old|exact(and_right _ _ _ cn)|field old|
 lift move branch ArithmeticStandardChainSyntax.chain_rename|lift move to_u ArithmeticStandardProgram.fact_rename|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move su)| |tower move bs|tower move ba].
 unfold fields;repeat first[solve[field sz]|solve[eapply transitive;[exact(and_left _ _ _ cn)|field sz]]|apply and_intro].
Qed.
Theorem along G M v L A B C D R N H S0 n t h z j u
 (mm:derives G(conditions M))(src:derives G(packet L n t h z))(branch:derives G(chain A B C D R N H S0))
 (to_u:derives G(path D S0 n t j u))(su:sc G n u)(size:derives G(fields(iterate 1650 v)n t h z j u))
 (bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(ba:derives G(Le(iterate 2352 v)(normal_bound M))):
 derives G(receipt M(iterate 2352 v)n u z).
Proof.
 eapply(ArithmeticFusedCountedObserver.use _ _ _ _ _ _ _ src);intros J f T F P Q move cm0 read0.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,iterate_rename.
 eapply(from_common J(rename_parameters f M)(rn f v)(rn f L)T F P Q(rn f A)(rn f B)(rn f C)(rn f D)(rn f R)(rn f N)(rn f H)(rn f S0)
 (rn f n)(rn f t)(rn f h)(rn f z)(rn f j)(rn f u));
 [lift move mm conditions_rename|exact cm0|exact read0|lift move branch ArithmeticStandardChainSyntax.chain_rename|lift move to_u ArithmeticStandardProgram.fact_rename|
 exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move su)| |tower move bs|tower move ba].
 pose proof(move _ size)as sz;rewrite ArithmeticFusedFixedStandardRead.fields_ren,iterate_rename in sz;exact sz.
Qed.
End ArithmeticFusedNormalFork.
Print Assumptions ArithmeticFusedNormalFork.along.
