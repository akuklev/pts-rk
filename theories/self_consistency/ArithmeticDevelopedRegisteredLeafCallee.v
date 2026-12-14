(** At an original application, a nonapplication operator that sweeps to a
    lambda must have selected the signed replacement. Recover its full row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSelectedStampWitness ArithmeticFusedSelectedTypedMarkWitness
 ArithmeticFusedSelectedTypedMarkTable ArithmeticDevelopedSourcePolicy ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedPathStart
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticOffsetSubstitutionSetup
 ArithmeticDevelopedOperandHeadCases ArithmeticDevelopedRegisteredLeaf ArithmeticDevelopedRegisteredOperandCopy ArithmeticOriginalApplicationOccurrences
 ArithmeticLiftedPassConstructors ArithmeticFusedZeroHead ArithmeticBinaryConstructors ArithmeticNormalInversion ArithmeticNormalizedFacts ArithmeticFactTransport
 ArithmeticDevelopedSignedMarkedPass ArithmeticDevelopedRegisteredOperator ArithmeticSourceModelWitnesses ArithmeticFusedOccurrenceCopyPolicy
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticUniformSweepProvenance
 ArithmeticUniformSweepSite ArithmeticLiftedPassEdges ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticRankedRedexProgram.
Module ArithmeticDevelopedRegisteredLeafCallee.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation cfg:=ArithmeticHereditaryNormalSetup.conditions.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation reg:=ArithmeticFusedSelectedIndexedQuery.contents. Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation grid:=ArithmeticLiftedPassConstructors.tables. Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Abbreviation bd:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation signed:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation clocks:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation core R P:=(ArithmeticFusedOccurrenceCopySweep.enrich(ArithmeticFusedOccurrenceCopyMotive.linked
 (ArithmeticFusedOccurrenceCopyDeep.nested(ArithmeticFusedOccurrenceCopyPolicy.gate P)R)R)).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|apply symmetry;assumption|exact tt].
Lemma rigid G X n E fn x C o (ok:derives G(cfg(obs X)))(caller:derives G(orig X n E fn x C o)):derives G(Not(shape true fn)).
Proof.
 pose(norm:=and_left _ _ _ (and_left _ _ _ caller));pose(atom:=and_left _ _ _ (ArithmeticFusedZeroHead.children G(obs X)ArithmeticBinaryConstructors.AppNode n fn x ok norm)).
 apply imp_intro;eapply(ArithmeticDevelopedRegisteredLeaf.split_head _ true fn _ (here G _)).
 intros J f A t more eq0.
 pose proof(more _ (under _ _ _ ok))as m;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in m.
 pose proof(more _ (under _ _ _ atom))as h;rewrite ArithmeticNormalizedFacts.fact_rename in h.
 eapply(ArithmeticNormalInversion.atomic_no_lambda J _ _ _ _ _ (rn f n)A t(ArithmeticHereditaryNormalSetup.normal_model _ _ m)).
 eapply ArithmeticFactTransport.transport;[|exact h];eqs.
Qed.
Theorem at_sweep_origin G X Z P w Q U D V T oh th (addr:nat->term) p n fn x C o u m raw label q y c A B
 (auth:derives G(grant X Z P w Q U D V T oh th))(level:derives G(Eq n(w 3)))
 (caller:derives G(orig X(addr 0)(addr 1)fn x C o))
 (registered:derives G(reg X Z P w(addr 0)(addr 1)(addr 2)(addr 3)(addr 4)(addr 5)fn(o 10)u m(pi(o 0)(o 1))(o 9)(o 11)))
 (first:bd G p(addr 4)u m)(last:bd G p n raw label)(past:derives G(path p(key(addr 4)u m)(key n raw label)))
 (nonapp:derives G(Not(shape false fn)))(tables:derives G(grid q))(edge:derives G(seen q n raw label y c))(end0:derives G(Eq y(lam A B))):
 derives G(And(signed X Z n D(lam A B)V c)(And(Eq(w 5)(lam A B))(Eq(w 6)c))).
Proof.
 assert(funding:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by(field auth).
 assert(ok:derives G(cfg(obs X)))by(field auth).
 pose(bank:=ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ auth).
 pose(choice:=ArithmeticDevelopedOperandHeadCases.at_root G X Z P w addr fn(pi(o 0)(o 1))(o 10)u m(o 9)(o 11)p n raw label q y c A B
  (and_left _ _ _ funding)level(ArithmeticDevelopedRegisteredOperandCopy.copies bank)registered first last past nonapp tables edge end0).
 pose(excluded:=rigid G X(addr 0)(addr 1)fn x C o ok caller).
 eapply or_elim;[exact choice|apply false_elim;eapply imp_elim;[apply under;exact excluded|apply here]|].
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(which:=and_right _ _ _ (here K H));pose(orig0:=under K H _ auth);pose(depth:=under K H _ level);pose(final:=under K H _ end0)end.
 assert(record:derives J(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(field orig0).
 pose(term0:=and_left _ _ _ which);pose(mark:=and_right _ _ _ which).
 assert(start:derives J(signed X Z n D raw V label)).
 { apply and_intro;[field orig0|]. eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ record)];eqs. }
 pose(result:=ArithmeticDevelopedSignedMarkedPass.at_operator J X Z q n D raw V label y c(under _ _ _ ok)(under _ _ _ tables)start(under _ _ _ edge)).
 pose(same:=ArithmeticDevelopedSignedMarkedPass.fixed J X Z q n D raw V label y c(under _ _ _ ok)(and_left _ _ _ start)(under _ _ _ tables)(and_right _ _ _ start)(under _ _ _ edge)).
 apply and_intro.
 - apply and_intro;[exact(and_left _ _ _ result)|]. eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ result)];eqs.
 - apply and_intro.
   + eapply transitivity;[apply symmetry;exact term0|eapply transitivity;[exact(and_left _ _ _ same)|exact final]].
   + eapply transitivity;[apply symmetry;exact mark|exact(and_right _ _ _ same)].
Qed.
Theorem at_sweep G X Z P w Q U D V T oh th (addr:nat->term) p n fn x C o u m raw label q y c A B
 (auth:derives G(grant X Z P w Q U D V T oh th))(level:derives G(Eq n(w 3)))
 (caller:derives G(orig X(addr 0)(addr 1)fn x C o))
 (registered:derives G(reg X Z P w(addr 0)(addr 1)(addr 2)(addr 3)(addr 4)(addr 5)fn(o 10)u m(pi(o 0)(o 1))(o 9)(o 11)))
 (first:bd G p(addr 4)u m)(last:bd G p n raw label)(past:derives G(path p(key(addr 4)u m)(key n raw label)))
 (nonapp:derives G(Not(shape false fn)))(tables:derives G(grid q))(edge:derives G(seen q n raw label y c))(end0:derives G(Eq y(lam A B))):
 derives G(signed X Z n D(lam A B)V c).
Proof.
 exact(and_left _ _ _ (at_sweep_origin G X Z P w Q U D V T oh th addr p n fn x C o u m raw label q y c A B auth level caller registered first last past nonapp tables edge end0)).
Qed.
Theorem at_firing G X Z P w Q U D V T oh th (addr:nat->term) p q fn x C o u m R Pol d old s r
 (auth:derives G(grant X Z P w Q U D V T oh th))(level:derives G(Eq(s 1)(w 3)))
 (caller:derives G(orig X(addr 0)(addr 1)fn x C o))
 (registered:derives G(reg X Z P w(addr 0)(addr 1)(addr 2)(addr 3)(addr 4)(addr 5)fn(o 10)u m(pi(o 0)(o 1))(o 9)(o 11)))
 (first:bd G p(addr 4)u m)(last:bd G p(s 1)(s 2)(s 4))(past:derives G(path p(key(addr 4)u m)(key(s 1)(s 2)(s 4))))
 (nonapp:derives G(Not(shape false fn)))(site:ArithmeticUniformSweepSite.site G(clocks R Pol)p q d(ArithmeticRankedRedexProgram.Application old)s(r 9))
 (kids:derives G(ArithmeticUniformSweepProvenance.call(clocks R Pol)p d old s r)):
 derives G(signed X Z(s 1)D(lam(r 2)(r 3))V(r 4)).
Proof.
 pose(store:=ArithmeticLiftedPassInvariant.graphs G(core R Pol)p q(ArithmeticUniformSweepSite.enabled site)).
 pose(edges:=ArithmeticLiftedPassEdges.children G(core R Pol)p d(ArithmeticRankedRedexProgram.Application old)s _ _ _ _ _ _ kids).
 eapply(at_sweep G X Z P w Q U D V T oh th addr p(s 1)fn x C o u m(s 2)(s 4)(ArithmeticLiftedPassStorage.fields p)(lam(r 2)(r 3))(r 4)(r 2)(r 3));
 first[assumption|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ store)))|exact(and_left _ _ _ edges)|apply eq_reflexivity].
Qed.
End ArithmeticDevelopedRegisteredLeafCallee.
Print Assumptions ArithmeticDevelopedRegisteredLeafCallee.at_firing.
