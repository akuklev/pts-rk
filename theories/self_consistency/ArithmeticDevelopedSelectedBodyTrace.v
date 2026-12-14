(** The body typed at the selected variable's dependent codomain is the
    source of the physical body that the first beta actually substitutes. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticBinaryConstructors
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram
 ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticUniformStampObservers ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticDevelopedTerminalGrades
 ArithmeticDevelopedSelectedBody ArithmeticDevelopedContractumBody ArithmeticDevelopedSelectedContractum ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetContractum
 ArithmeticDevelopedOffsetInduction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSelectedBodyTrace.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation md:=ArithmeticUniformStampObservers.models.
Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMark.row.
Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true). Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation prefix:=ArithmeticDevelopedOffsetPrefix.path. Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation shift P:=(ArithmeticOffsetShiftCoherenceSetup.renamed(ArithmeticOffsetSubstitutionSetup.coherence P)).
Local Abbreviation cfg:=ArithmeticOffsetSubstitutionSetup.conditions. Local Abbreviation W:=ArithmeticOffsetSubstitutionSetup.offset_bound.
Local Abbreviation R:=ArithmeticOffsetSubstitutionSetup.offset_syntax. Local Abbreviation O:=ArithmeticOffsetSubstitutionSetup.offset_table.
Local Abbreviation run:=ArithmeticDevelopedSelectedContractum.contractum. Local Abbreviation data:=ArithmeticDevelopedSelectedBody.data.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation goal0:=ArithmeticDevelopedContractumBody.observation.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Definition follow G P p q n k uf A t al bl m F L x b y a i X:=forall J f A0 t0,mv G J f->derives J(Eq(rn f uf)(binary TLam A0 t0))->
 derives J(shift(rp f P)Zero(rn f k)(rn f A)A0)->derives J(shift(rp f P)(Succ Zero)(rn f k)(rn f t)t0)->
 goal0 J(ren f p)(ren f q)(rn f n)A0 t0(rn f al)(rn f bl)(rn f m)(rn f F)(rn f L)(rn f x)(rn f b)(rn f y)(rn f a)(rn f i)(rename_formula f X).
Definition observe G X Z P p q n0 D u T l0 i j n k uf m F L x b y a out:=forall K f s,mv G K f->
 (forall h,h<19->derives K(Le(s h)(ArithmeticFusedSelectedTypedMark.width(rx f X))))->
 derives K(data(rx f X)(rn f Z)(rn f n0)(rn f D)(rn f u)(rn f T)(rn f l0)(rn f i)(rn f j)s)->
 follow K(rp f P)(ren f p)(ren f q)(rn f n)(rn f k)(rn f uf)(s 0)(s 1)(s 7)(s 8)(rn f m)(rn f F)(rn f L)(rn f x)(rn f b)(rn f y)(rn f a)(rn f i)(rename_formula f out).
Theorem at_source G X Z P p q n0 D u T l0 i j n k uf l m F L x b y a out
 (table:derives G(chart X Z))(ranked:derives G(rank(src X)))(at0:derives G(signed X Z n0 D u T l0))(lam:derives G(shape u))(reading:derives G(read(src X)n0 u l0 i j))
 (config:derives G(cfg P))(offset:derives G(shift P Zero k u uf))(mark:derives G(Eq l l0))(physical:derives G(md p))
 (start:bounds G p n uf l)(stop:bounds G p m F L)(route:derives G(prefix p(key n uf l)(key m F L)))(act:derives G(run q m F x L b y a i))
 (go:observe G X Z P p q n0 D u T l0 i j n k uf m F L x b y a out):derives G out.
Proof.
 eapply(ArithmeticDevelopedSelectedBody.from_read G X Z n0 D u T l0 i j out table ranked at0 lam reading).
 intros K f s ext fit body.
 pose proof(ext _ config)as cf;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename in cf.
 pose(graph:=ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ (ArithmeticOffsetSubstitutionSetup.coherence_conditions _ _ cf)).
 pose proof(ext _ offset)as sh;unfold ArithmeticOffsetShiftCoherenceSetup.renamed in sh;rewrite ArithmeticOffsetShiftProgram.fact_rename in sh.
 pose proof(ext _ route)as pre;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in pre.
 pose(eqL:=transitivity _ _ _ _ (ext _ mark)(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ body)))).
 eapply(ArithmeticDevelopedContractumBody.at_offset K(W(rp f P))(R(rp f P))(Succ(W(rp f P)))(O(rp f P))(ren f p)(ren f q)(rn f n)(s 0)(s 1)(s 6)(rn f i)(s 7)(s 8)(rn f k)(rn f uf)(rn f l)
 (rn f m)(rn f F)(rn f L)(rn f x)(rn f b)(rn f y)(rn f a)(rn f i)(rename_formula f out)graph);[|exact eqL|lift ext physical ArithmeticUniformStampObservers.models_ren|
 exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext start)|exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ ext stop)|exact pre|
 lift ext act ArithmeticDevelopedSelectedContractum.ren|exact(go K f s ext fit body)].
 eapply ArithmeticFactTransport.transport;[|exact sh];repeat first[split|exact tt|apply eq_reflexivity|exact(and_left _ _ _ body)].
Qed.
Theorem at_caller G X Z P w Q U D V T oh th N E k c n Y fn arg C o uf l p q m F L x b y a out
 (allow:derives G(grant X Z P w Q U D V T oh th))(base:derives G(anchor X P w N E k c n Y))(orig:derives G(original X N E fn arg C o))
 (selected:derives G(pick(box w)c fn))(lam:derives G(shape(w 5)))(et:derives G(Eq uf Y))(el:derives G(Eq l(w 6)))
 (mp:derives G(md p))(start:bounds G p n uf l)(stop:bounds G p m F L)(pre:derives G(prefix p(key n uf l)(key m F L)))(act:derives G(run q m F x L b y a(o 3)))
 (go:observe G X Z P p q(w 3)D(w 5)V(w 6)(o 3)(o 5)n k uf m F L x b y a out):derives G out.
Proof.
 assert(bank:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field allow).
 pose(rd:=ArithmeticDevelopedTerminalGrades.terminal G X P w N E k c n Y fn arg C o ltac:(field allow)(and_right _ _ _ (and_right _ _ _ bank))ltac:(field allow)base orig selected lam).
 assert(stamp:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(field allow).
 eapply(at_source G X Z P p q(w 3)D(w 5)V(w 6)(o 3)(o 5)n k uf l m F L x b y a out);[field allow|exact(and_left _ _ _ bank)|exact(and_right _ _ _ stamp)|exact lam|exact rd|
 assert(funded:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by(field allow);exact(and_left _ _ _ funded)| |exact el|exact mp|exact start|exact stop|exact pre|exact act|exact go].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ base))))];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact et].
Qed.
End ArithmeticDevelopedSelectedBodyTrace.
Print Assumptions ArithmeticDevelopedSelectedBodyTrace.at_caller.
