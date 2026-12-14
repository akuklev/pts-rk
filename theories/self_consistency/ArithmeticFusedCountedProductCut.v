(** Reconstruct the raw substitution in a classifier read from its
    original source table. A counted dependent occurrence funds the
    read of that raw target and supplies its actual endpoint. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticFusedFixedStandardRead
 ArithmeticFusedPathDeclarationReadCut ArithmeticNeutralSquareHeights ArithmeticElementaryForwardCapacity ArithmeticProjectedRawInput ArithmeticTypedSourcePackets
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticFusedPaidReadReturn ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticClauseAssignments ArithmeticCallBounds ArithmeticModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPaidProductFork ArithmeticFusedCountedObserver ArithmeticFusedScopedRaw.
Module ArithmeticFusedCountedProductCut.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation recpt:=ArithmeticFusedFixedStandardRead.receipt.
Local Abbreviation raw W R k u X y:=(fact R(Succ W)Substitute[k;u;X;y]).
Local Abbreviation lim:=ArithmeticElementaryForwardCapacity.limit.
Local Opaque iterate.
Local Ltac fund m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.

Local Abbreviation packet:=ArithmeticFusedCountedObserver.packet.
Definition result G K v n k u T z X:=forall J f rawT h,mv G J f->
 derives J(Le rawT(iterate 153(rn f v)))->derives J(Le h(iterate 2352(rn f v)))->
 derives J(raw(syntax_bound(rename_parameters f K))(syntax_table(rename_parameters f K))(rn f k)(rn f u)(rn f T)rawT)->
 derives J(read(rename_parameters f K)(rn f n)rawT h(rn f z))->derives J(rename_formula f X).

Lemma at_target G Q M v n k u t d T I R old c z B y X
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(cut:derives G(Le k n))(su:sc G n u)
 (rr:derives G(read Q(Succ n)t d T))(mo:derives G(model I R(Succ I)))(sub:derives G(raw I R k u t old))
 (paid:derives G(packet B n old c z))(cn:derives G(Le n v))(dd:derives G(Le d v))
 (oo:derives G(Le old(iterate 1650 v)))(cc:derives G(Le c(iterate 1650 v)))(zz:derives G(Le z(iterate 1650 v)))
 (bs:derives G(Le(iterate 2352 v)(syntax_bound M)))(bn:derives G(Le(iterate 2352 v)(normal_bound M)))
 (target:ArithmeticProjectedRawInput.value G v n k u T y)(go:result G M v n k u T z X):derives G X.
Proof.
 destruct target as [table mr val sy yy].
 pose(sm:=height_monotone 153 2352 ltac:(lia)G v).
 pose(copy:=ArithmeticModelCarrier.original_fact G _ _ _ _ Substitute _ (transitive _ _ _ _ sm bs)mr(original_model _ _ mm)val).
 pose(inc:=increasing 1650 G v).
 assert(size:derives G(ArithmeticFusedFixedStandardRead.fields(iterate 1650 v)n old d z d y)).
 {unfold ArithmeticFusedFixedStandardRead.fields;repeat first[exact oo|exact zz|solve[eapply transitive;[exact cn|exact inc]]|solve[eapply transitive;[exact dd|exact inc]]|solve[eapply transitive;[exact yy|apply height_monotone;lia]]|apply and_intro]. }
 pose(output:=ArithmeticFusedPaidProductFork.named G Q M v n k u t d T I R _ table old y B c z mq mm cut su sy rr mo sub mr val paid cc size bs bn).
 unfold recpt in output;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact output];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G(iterate 2352 v)F);pose(J:=F::C);pose(r:=here C F)end.
 pose(f:=fun j=>1+j). apply(go J f(rn f y)(Var 0)m);[fund m yy| |lift m copy fact_rename|exact r].
 rewrite <-iterate_rename;apply under,ArithmeticClauseAssignments.variable_bound;lia.
Qed.
Theorem copied G Q K v n k u t d T I R old c z B X
 (mq:derives G(conditions Q))(mk:derives G(conditions K))(cut:derives G(Le k n))(su:sc G n u)
 (rr:derives G(read Q(Succ n)t d T))(mo:derives G(model I R(Succ I)))(sub:derives G(raw I R k u t old))(paid:derives G(packet B n old c z))
 (cn:derives G(Le(normal_bound Q)v))(uu:derives G(Le u v))(hh:derives G(Le c(iterate 1650 v)))(zz:derives G(Le z(iterate 1650 v)))
 (bs:derives G(Le(iterate 2352 v)(syntax_bound K)))(bn:derives G(Le(iterate 2352 v)(normal_bound K)))(go:result G K v n k u T z X):derives G X.
Proof.
 pose(b:=fun i=>transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G Q(Succ n)t d T i rr)cn).
 pose(nn:=ArithmeticCallBounds.forget_successor _ _ _ (b 0)).
 pose(W:=ArithmeticReadbackScopeBounds.limit(syntax_bound Q)(normal_bound Q)).
 eapply(ArithmeticProjectedRawInput.fresh G W X);intros J f table m mr.
 pose(Q1:=rename_parameters f Q). pose(config:=ltac:(lift m mq conditions_rename):derives J(conditions Q1)).
 pose proof(m _ rr)as source;rewrite ArithmeticTypedSourcePackets.read_rename in source.
 assert(scope:sc J(Succ(rn f n))(rn f T)).
 { exists(rn f W),table;split;[exact mr|]. eapply(ArithmeticReadbackScopes.scoped J ArithmeticReadbackScopeSyntax.NormalRead true);
   [unfold W;rewrite ArithmeticReadbackScopeBounds.limit_rename;apply reflexive|exact(original_model _ _ config)|exact mr|exact(normal_model _ _ config)|exact source]. }
 assert(input_scope:sc J(Succ(rn f n))(rn f t)).
 {exists(rn f W),table;split;[exact mr|]. eapply(ArithmeticReadbackScopes.scoped J ArithmeticReadbackScopeSyntax.NormalRead false);
  [unfold W;rewrite ArithmeticReadbackScopeBounds.limit_rename;apply reflexive|exact(original_model _ _ config)|exact mr|exact(normal_model _ _ config)|exact source]. }
 pose(oo:=ArithmeticFusedScopedRaw.bound J(rn f v)(rn f n)(rn f k)(rn f u)(rn f t)(rn f old)(rn f I)(rn f R)
  ltac:(lift m mo model_rename)ltac:(lift m sub fact_rename)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)input_scope(m _ cut)(m _ nn)(m _ uu)(m _ (b 1))).
 eapply(ArithmeticProjectedRawInput.observe J(rn f v)(rn f n)(rn f k)(rn f u)(rn f T)_ (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)scope(m _ cut)(m _ nn)(m _ uu)(m _ (b 3))).
 intros L g y more target;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more). rewrite !rename_term_comp in target.
 eapply(at_target L(rename_parameters fg Q)(rename_parameters fg K)(rn fg v)(rn fg n)(rn fg k)(rn fg u)(rn fg t)(rn fg d)(rn fg T)
 (rn fg I)(rn fg R)(rn fg old)(rn fg c)(rn fg z)(rn fg B)y _ ltac:(lift both mq conditions_rename)ltac:(lift both mk conditions_rename)
 (both _ cut)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ both su)ltac:(lift both rr ArithmeticTypedSourcePackets.read_rename)
 ltac:(lift both mo model_rename)ltac:(lift both sub fact_rename)ltac:(lift both paid ArithmeticFusedCountedObserver.packet_ren)(both _ nn)(both _ (b 2))
 ltac:(pose proof(more _ oo)as ob;cbn[rename_formula]in ob;rewrite iterate_rename,!rename_term_comp in ob;eapply transitive;[exact ob|apply height_monotone;lia])ltac:(fund both hh)ltac:(fund both zz)ltac:(fund both bs)ltac:(fund both bn)target).
 intros L1 l a h0 last ab cb s rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;unfold fg in *;rewrite !rename_term_comp in ab,cb.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in s,rd;unfold raw in s;repeat rewrite rename_term_comp in s;repeat rewrite rename_term_comp in rd.
 exact(go L1 _ a h0 (ArithmeticSourceStageSelection.compose _ _ _ _ _ both last)ab cb s rd).
Qed.
End ArithmeticFusedCountedProductCut.
Print Assumptions ArithmeticFusedCountedProductCut.copied.
