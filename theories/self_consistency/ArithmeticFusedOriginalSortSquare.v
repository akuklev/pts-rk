(** An original application whose classifier read ends at a literal sort.
    Substitution interchange constructs the inner classifier substitution
    at the very endpoint used by the substituted caller. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedSourcePackets ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedRawInput
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedPathDeclarationSquare ArithmeticFusedPathDeclarationSquareRows
 ArithmeticFusedPathDeclarationNeutralSquare ArithmeticNeutralInterchangeSquare ArithmeticSubstitutionInterchangeConstruction
 ArithmeticFusedDirectSortRead ArithmeticNeutralClassifierReadback ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticDomainSyntax
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSingleModelSelection ArithmeticFusedPathDeclarationApplicationSource ArithmeticNeutralScopeInputs
 ArithmeticFusedZeroSelection ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors.
Module ArithmeticFusedOriginalSortSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation srt:=(unary TSort). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation dia:=ArithmeticFusedPathDeclarationSquare.diagram. Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation raw W R k u t x:=(fact R(Succ W)Substitute[k;u;t;x]).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation recpt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Ltac size_up m h:=let b:=fresh in pose proof(m _ h)as b;cbn[rename_formula]in b;rewrite iterate_rename in b;exact b.
Local Ltac sc_up m h:=exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m h).
Local Opaque iterate.

Lemma inner G W R n k u a B s ar br ur total Z
 (data0:derives G(dia W R n k u a B s ar br ur total))
 (use:forall J f I T,mv G J f->derives J(model I T(Succ I))->derives J(raw I T Zero(rn f ar)(rn f br)(rn f total))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(inter:=ArithmeticSubstitutionInterchangeConstruction.construct G W R n Zero k a u ur B s total br ar ltac:(field data0)(zero G k)
    ltac:(field data0)ltac:(field data0)ltac:(field data0)ltac:(field data0)ltac:(field data0)ltac:(field data0)ltac:(field data0)ltac:(field data0)ltac:(field data0)).
 eapply ex_elim;[exact inter|].
 match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
   pose(p:=ArithmeticNeutralInterchangeSquare.moved_pair _ W(Var 0)(rn S ar)(rn S br)(rn S total)(and_right _ _ _ (here C A)))end.
 exact(use _ S _ (Var 0)m(and_left _ _ _ p)(and_right _ _ _ p)).
Qed.

Lemma at_diagram G Q M v W R n k u a B s ar br ur total h c
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))
 (su:sc G n u)(sa:sc G n ar)(sb:sc G(Succ n)br)(nn:derives G(Le n v))(uu:derives G(Le u v))(aa:derives G(Le ar v))(bb:derives G(Le br v))
 (rd:derives G(read Q(Succ n)s h(srt c)))(data0:derives G(dia W R n k u a B s ar br ur total)):derives G(recpt M n ar br(srt c)).
Proof.
 eapply(inner G W R n k u a B s ar br ur total _ data0);intros J f I T m mt rr.
 rewrite ArithmeticNeutralClassifierReadback.receipt_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ rd)as rd1;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticArgumentPruning.unary_rename in rd1.
 pose proof(m _ data0)as ds;rewrite ArithmeticFusedPathDeclarationSquare.diagram_ren in ds.
 eapply(ArithmeticFusedDirectSortRead.classifier J(rename_parameters f Q)(rename_parameters f M)(rn f v)(rn f n)(rn f k)(rn f u)(rn f s)(rn f h)(rn f c)(rn f ar)(rn f br)
   (rn f total)(rn f W)(rn f R)I T ltac:(lift m mq conditions_rename)ltac:(lift m mm conditions_rename)(m _ cs)(m _ cn)ltac:(size_up m bs)ltac:(size_up m bn)
   ltac:(field ds)ltac:(sc_up m su)ltac:(sc_up m sa)ltac:(sc_up m sb)(m _ nn)(m _ uu)(m _ aa)(m _ bb)rd1 ltac:(field ds)ltac:(field ds)mt rr).
Qed.

Lemma named G Q M v n k u a B s ar br ur total h c
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 1264 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))(cut:derives G(Le k n))
 (su:sc G n u)(old_a:sc G(Succ n)a)(old_b:sc G(Succ(Succ n))B)(sa:sc G n ar)(sb:sc G(Succ n)br)
 (nn:derives G(Le n v))(uu:derives G(Le u v))(aa:derives G(Le ar v))(bb:derives G(Le br v))
 (rd:derives G(read Q(Succ n)s h(srt c)))(old:wit G Substitute[Zero;a;B;s])(second:wit G Substitute[k;u;s;total])
 (sh:wit G Shift[Zero;u;ur])(cod:wit G Substitute[Succ k;ur;B;br])(arg:wit G Substitute[k;u;a;ar]):derives G(recpt M n ar br(srt c)).
Proof.
 eapply(ArithmeticFusedPathDeclarationSquareRows.collect G n k u a B s ar br ur total _ cut old_b old_a su old second sh cod arg).
 intros J f W R m ds;rewrite ArithmeticNeutralClassifierReadback.receipt_ren,ArithmeticArgumentPruning.unary_rename.
 pose proof(m _ rd)as h0;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticArgumentPruning.unary_rename in h0.
 eapply(at_diagram J(rename_parameters f Q)(rename_parameters f M)(rn f v)W R(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f s)(rn f ar)(rn f br)(rn f ur)(rn f total)
   (rn f h)(rn f c)ltac:(lift m mq conditions_rename)ltac:(lift m mm conditions_rename)(m _ cs)(m _ cn)ltac:(size_up m bs)ltac:(size_up m bn)
   ltac:(sc_up m su)ltac:(sc_up m sa)ltac:(sc_up m sb)(m _ nn)(m _ uu)(m _ aa)(m _ bb)h0 ds).
Qed.

Theorem at_original G Q N M v j n C k u f a da A B ca i cb l s h script ar br ur
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(cs:derives G(Le(syntax_bound Q)v))(cn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 3413 v)(syntax_bound M)))(bn:derives G(Le(iterate 1264 v)(normal_bound M)))(cut:derives G(Le k n))
 (su:sc G n u)(sa:sc G n ar)(sb:sc G(Succ n)br)(nn:derives G(Le n v))(uu:derives G(Le u v))(aa:derives G(Le ar v))(bb:derives G(Le br v))
 (original:derives G(mix Q N j(Succ n)C f a(srt da)A B ca i cb l s h script))
 (sh:wit G Shift[Zero;u;ur])(cod:wit G Substitute[Succ k;ur;B;br])(arg:wit G Substitute[k;u;a;ar]):derives G(recpt M n ar br(srt da)).
Proof.
 pose(room:=ArithmeticNeutralScopeInputs.source G Q M v cs cn bs).
 pose(arg0:=and_left _ _ _ (and_right _ _ _ original)).
 pose(decl:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ original)))).
 pose(old_a:=ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mm room(and_left _ _ _ (and_left _ _ _ arg0))).
 pose(old_b:=ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mm room(and_left _ _ _ decl)).
 assert(r0:derives G(raw(syntax_bound Q)(syntax_table Q)Zero a B s))by field original.
 assert(rd:derives G(read Q(Succ n)s h(srt da)))by field original.
 pose(ss:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field G Q(Succ n)s h(srt da)1 rd)cn).
 pose(ms:=original_model _ _ mq).
 eapply(ArithmeticFusedSymbolicClassifierAdvance.scope_of G(syntax_bound Q)(syntax_table Q)(Succ n)B a s _ ms r0 old_a old_b).
 intros J g m scoped.
 eapply(ArithmeticProjectedRawInput.observe J(rn g v)(rn g n)(rn g k)(rn g u)(rn g s)_
   ltac:(sc_up m su)scoped(m _ cut)(m _ nn)(m _ uu)(m _ ss)).
 intros K e total more [T mt r2 _ _];rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticNeutralClassifierReadback.receipt_ren,ArithmeticArgumentPruning.unary_rename.
 pose(fg:=fun t=>e(g t));pose(both:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose proof(both _ rd)as hd;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticArgumentPruning.unary_rename in hd.
 repeat rewrite rename_term_comp in r2. rewrite rename_term_comp in mt.
 eapply(named K(rename_parameters fg Q)(rename_parameters fg M)(rn fg v)(rn fg n)(rn fg k)(rn fg u)(rn fg a)(rn fg B)(rn fg s)(rn fg ar)(rn fg br)(rn fg ur)total(rn fg h)(rn fg da)
   ltac:(lift both mq conditions_rename)ltac:(lift both mm conditions_rename)(both _ cs)(both _ cn)ltac:(size_up both (transitive _ _ _ _ (height_monotone 1264 3413 ltac:(lia)G v)bs))
   ltac:(size_up both bn)(both _ cut)ltac:(sc_up both su)ltac:(sc_up both old_a)ltac:(sc_up both old_b)ltac:(sc_up both sa)ltac:(sc_up both sb)
   (both _ nn)(both _ uu)(both _ aa)(both _ bb)hd).
 - exact(ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ both (ArithmeticFusedPathDeclarationNeutralSquare.line _ _ _ _ mq r0)).
 - exists(iterate 153(rn fg v)),T;split;[exact mt|exact r2].
 - exact(ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ both sh).
 - exact(ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ both cod).
 - exact(ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ both arg).
Qed.
End ArithmeticFusedOriginalSortSquare.
Print Assumptions ArithmeticFusedOriginalSortSquare.at_original.
