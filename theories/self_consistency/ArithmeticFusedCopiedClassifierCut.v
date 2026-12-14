(** A paid dependent classifier on the source side of the original read
    determines a read of the copied result in the designated checker.
    Construct the copied target and its scope before cutting the read. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticFusedFixedStandardRead
 ArithmeticFusedPathDeclarationReadCut ArithmeticNeutralSquareHeights ArithmeticElementaryForwardCapacity ArithmeticProjectedRawInput ArithmeticTypedSourcePackets
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint
 ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds ArithmeticFusedPaidReadReturn ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticClauseAssignments ArithmeticCallBounds ArithmeticModelCarrier.
Module ArithmeticFusedCopiedClassifierCut.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation recpt:=ArithmeticFusedFixedStandardRead.receipt.
Local Abbreviation raw W R k u X y:=(fact R(Succ W)Substitute[k;u;X;y]).
Local Abbreviation lim:=ArithmeticElementaryForwardCapacity.limit.
Local Opaque iterate.
Local Ltac fund m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.

Lemma named G Q P K w n k u t d T I R old I1 S0 y h z
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mk:derives G(conditions K))(cut:derives G(Le k n))(su:sc G n u)
 (rr:derives G(read Q(Succ n)t d T))(mo:derives G(model I R(Succ I)))(sub:derives G(raw I R k u t old))
 (my:derives G(model I1 S0(Succ I1)))(sy:derives G(raw I1 S0 k u T y))(scope:sc G n y)(paid:derives G(read P n old h z))
 (nn:derives G(Le n w))(oo:derives G(Le old w))(hh:derives G(Le h w))(zz:derives G(Le z w))(dd:derives G(Le d w))(yy:derives G(Le y w))
 (bs:derives G(Le(lim w)(syntax_bound K)))(bn:derives G(Le(lim w)(normal_bound K))):derives G(recpt K(lim w)n y z).
Proof.
 eapply(ArithmeticFusedPathDeclarationReadCut.named G Q n k u t d T I R I1 S0 old y _ mq cut rr su mo sub my sy).
 intros J f A B C D U N H S i m tables bound path.
 rewrite ArithmeticFusedFixedStandardRead.receipt_ren,ArithmeticElementaryForwardCapacity.limit_rename.
 eapply(ArithmeticFusedFixedStandardRead.along J(rename_parameters f P)(rename_parameters f K)(rn f w)A B C D U N H S
 (rn f n)(rn f old)(rn f h)(rn f z)i(rn f y)ltac:(lift m mp conditions_rename)ltac:(lift m paid ArithmeticTypedSourcePackets.read_rename)
 tables path (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope)ltac:(lift m mk conditions_rename)).
 - apply and_intro;[exact(m _ nn)|apply and_intro;[exact(m _ oo)|apply and_intro;[exact(m _ hh)|apply and_intro;[exact(m _ zz)|apply and_intro]]]].
   + exact(transitive _ _ _ _ bound(m _ dd)).
   + exact(m _ yy).
 - pose proof(m _ bs)as b;cbn[rename_formula]in b;rewrite ArithmeticElementaryForwardCapacity.limit_rename in b;exact b.
 - pose proof(m _ bn)as b;cbn[rename_formula]in b;rewrite ArithmeticElementaryForwardCapacity.limit_rename in b;exact b.
Qed.

Definition result G K v n k u T z X:=forall J f rawT h,mv G J f->
 derives J(Le rawT(iterate 153(rn f v)))->derives J(Le h(iterate 3157(rn f v)))->
 derives J(raw(syntax_bound(rename_parameters f K))(syntax_table(rename_parameters f K))(rn f k)(rn f u)(rn f T)rawT)->
 derives J(read(rename_parameters f K)(rn f n)rawT h(rn f z))->derives J(rename_formula f X).
Lemma price v:lim(iterate 1451 v)=iterate 3157 v.
Proof. unfold lim;rewrite ArithmeticNeutralSquareHeights.forward,<-iterate_add;reflexivity. Qed.

Lemma at_target G Q P K v n k u t d T I R old y h z X
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mk:derives G(conditions K))(cut:derives G(Le k n))(su:sc G n u)
 (rr:derives G(read Q(Succ n)t d T))(mo:derives G(model I R(Succ I)))(sub:derives G(raw I R k u t old))
 (paid:derives G(read P n old h z))(nn:derives G(Le n v))(dd:derives G(Le d v))
 (oo:derives G(Le old(iterate 1451 v)))(hh:derives G(Le h(iterate 1451 v)))(zz:derives G(Le z(iterate 1451 v)))
 (bs:derives G(Le(iterate 3413 v)(syntax_bound K)))(bn:derives G(Le(iterate 3413 v)(normal_bound K)))
 (target:ArithmeticProjectedRawInput.value G v n k u T y)(go:result G K v n k u T z X):derives G X.
Proof.
 destruct target as [table mr val sy yy].
 pose(sm:=height_monotone 3157 3413 ltac:(lia)G v).
 assert(copy:derives G(raw(syntax_bound K)(syntax_table K)k u T y)).
 { eapply ArithmeticModelCarrier.original_fact;[|exact mr|exact(original_model _ _ mk)|exact val].
   eapply transitive;[apply(height_monotone 153 3413);lia|exact bs]. }
 pose proof(named G Q P K(iterate 1451 v)n k u t d T I R old _ table y h z mq mp mk cut su rr mo sub mr val sy paid
 (transitive _ _ _ _ nn(increasing 1451 G v))oo hh zz(transitive _ _ _ _ dd(increasing 1451 G v))
 (transitive _ _ _ _ yy(height_monotone 153 1451 ltac:(lia)G v))
 ltac:(rewrite price;exact(transitive _ _ _ _ sm bs))ltac:(rewrite price;exact(transitive _ _ _ _ sm bn)))as output.
 rewrite price in output;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact output];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 1 G(iterate 3157 v)F);pose(J:=F::C);pose(r:=here C F)end.
 pose(f:=fun j=>1+j). apply(go J f(rn f y)(Var 0)m);[fund m yy| |lift m copy fact_rename|exact r].
 rewrite <-iterate_rename;apply under,ArithmeticClauseAssignments.variable_bound;lia.
Qed.

Theorem copied G Q P K v n k u t d T I R old h z X
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(mk:derives G(conditions K))(cut:derives G(Le k n))(su:sc G n u)
 (rr:derives G(read Q(Succ n)t d T))(mo:derives G(model I R(Succ I)))(sub:derives G(raw I R k u t old))(paid:derives G(read P n old h z))
 (cn:derives G(Le(normal_bound Q)v))(uu:derives G(Le u v))(oo:derives G(Le old(iterate 1451 v)))(hh:derives G(Le h(iterate 1451 v)))(zz:derives G(Le z(iterate 1451 v)))
 (bs:derives G(Le(iterate 3413 v)(syntax_bound K)))(bn:derives G(Le(iterate 3413 v)(normal_bound K)))(go:result G K v n k u T z X):derives G X.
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
 eapply(ArithmeticProjectedRawInput.observe J(rn f v)(rn f n)(rn f k)(rn f u)(rn f T)_ (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m su)scope(m _ cut)(m _ nn)(m _ uu)(m _ (b 3))).
 intros L g y more target;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun i=>g(f i)). pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more). rewrite !rename_term_comp in target.
 eapply(at_target L(rename_parameters fg Q)(rename_parameters fg P)(rename_parameters fg K)(rn fg v)(rn fg n)(rn fg k)(rn fg u)(rn fg t)(rn fg d)(rn fg T)
 (rn fg I)(rn fg R)(rn fg old)y(rn fg h)(rn fg z)_ ltac:(lift both mq conditions_rename)ltac:(lift both mp conditions_rename)ltac:(lift both mk conditions_rename)
 (both _ cut)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ both su)ltac:(lift both rr ArithmeticTypedSourcePackets.read_rename)
 ltac:(lift both mo model_rename)ltac:(lift both sub fact_rename)ltac:(lift both paid ArithmeticTypedSourcePackets.read_rename)(both _ nn)(both _ (b 2))
 ltac:(fund both oo)ltac:(fund both hh)ltac:(fund both zz)ltac:(fund both bs)ltac:(fund both bn)target).
 intros L1 l a c last ab cb s rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;unfold fg in *;rewrite !rename_term_comp in ab,cb.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in s,rd;unfold raw in s;repeat rewrite rename_term_comp in s;repeat rewrite rename_term_comp in rd.
 exact(go L1 _ a c (ArithmeticSourceStageSelection.compose _ _ _ _ _ both last)ab cb s rd).
Qed.
End ArithmeticFusedCopiedClassifierCut.
Print Assumptions ArithmeticFusedCopiedClassifierCut.copied.
