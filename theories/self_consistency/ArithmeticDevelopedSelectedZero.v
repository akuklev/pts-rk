(** When the indexed substitution selects its operand, the physical copy
    carries the operand's original zero-cap entry at the actual binder depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticRankedRedexProgram ArithmeticRankStampShiftSupply ArithmeticRankedOffsetSupply
 ArithmeticSelectedStampWitness ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticFusedSelectedContext ArithmeticFusedSelectedPathStart
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedTypedMarkWitness ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSelectedZero.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ranks:=ArithmeticSelectedStampWitness.ranks.
Local Abbreviation graph:=ArithmeticRankedRedexProgram.model. Local Abbreviation entry:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation rm:=ArithmeticRankStampWitness.graph. Local Abbreviation mark:=ArithmeticRankStampWitness.entry.
Local Abbreviation cap:=ArithmeticRankStampWitness.carrier. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation raw:=ArithmeticOffsetSubstitutionSetup.raw_source_bound.
Local Abbreviation rawtab:=ArithmeticOffsetSubstitutionSetup.raw_source_table. Local Abbreviation src:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation state:=ArithmeticFusedSelectedContext.state.
Local Abbreviation off P:=(ArithmeticOffsetShiftCoherenceSetup.renamed(ArithmeticOffsetSubstitutionSetup.coherence P)).
Local Abbreviation facts:=ArithmeticDevelopedSourcePolicy.facts. Local Abbreviation contents:=ArithmeticFusedSelectedIndexedQuery.contents.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Theorem at_depth_with_raw G X Z P w Q U D V T oh th N E b n x u a Y
 (granted:derives G(facts X Z P w Q U D V T oh th))(st0:derives G(state X P w N E b n x))
 (Nsmall:derives G(Le N(ArithmeticHereditaryNormalSetup.normal_bound(obs X))))
 (term_eq:derives G(Eq u x))(label_eq:derives G(Eq a(w 6)))
 (use:forall K f W R bound A,ext G K f->derives K(ArithmeticCheckerFacts.model bound R(Succ bound))->derives K(graph W R(Succ bound)A)->derives K(entry A W Zero(rn f n)(rn f u)(rn f a)(rn f(w 7))(rn f oh))->derives K(rename_formula f Y)):derives G Y.
Proof.
 pose(parent:=obs X). assert(F:derives G(fund X P w))by(field granted).
 assert(md:derives G(ArithmeticDevelopedSourceChecks.models X w))by(field granted).
 assert(gph:derives G(rm parent(ranks X)))by(exact(and_left _ _ _ md)).
 assert(signed:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(field granted).
 pose(rank0:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ signed)))).
 assert(bsmall:derives G(Le b(base P))).
 {eapply transitive;[|exact(and_left _ _ _ (and_right _ _ _ F))];eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
  eapply left_equality;[exact(and_left _ _ _ st0)|exact Nsmall]. }
 eapply(ArithmeticRankedOffsetSupply.observer G P(cap parent)Y);intros K f A mv fresh.
 pose(P0:=rp f P). pose proof(mv _ gph)as orig;unfold rm in orig;rewrite ArithmeticRankedRedexProgram.model_rename in orig.
 pose proof(mv _ rank0)as initial;unfold mark in initial;rewrite ArithmeticRankedRedexProgram.fact_rename in initial.
 pose proof(mv _ F)as funded;rewrite ArithmeticFusedSelectedPathStart.funded_ren in funded.
 pose proof(mv _ st0)as at_depth;rewrite ArithmeticFusedSelectedContext.state_ren in at_depth.
 pose(shifted:=ArithmeticRankedOffsetSupply.term K P0(rn f(cap parent))(rn f(ranks X))(rn f(ArithmeticHereditaryNormalSetup.syntax_table parent))
 (Succ(rn f(ArithmeticHereditaryNormalSetup.syntax_bound parent)))A Zero(rn f(w 3))(rn f(w 5))(rn f(w 6))(rn f(w 7))(rn f oh)Zero(rn f b)(rn f x)
 (and_left _ _ _ funded)orig initial fresh(mv _ bsmall)(zero _ _)(and_right _ _ _ (and_right _ _ _ funded))
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ at_depth)))).
 pose(raw_model:=ArithmeticOffsetSubstitutionSetup.raw_source_model K P0(and_left _ _ _ funded)).
 eapply(use K f _ _ _ A mv raw_model fresh);eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ shifted)].
 repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact(and_left _ _ _ (and_right _ _ _ at_depth))|apply symmetry;exact(mv _ term_eq)|apply symmetry;exact(mv _ label_eq)].
Qed.
Theorem at_depth G X Z P w Q U D V T oh th N E b n x u a Y
 (granted:derives G(facts X Z P w Q U D V T oh th))(st0:derives G(state X P w N E b n x))
 (Nsmall:derives G(Le N(ArithmeticHereditaryNormalSetup.normal_bound(obs X))))
 (term_eq:derives G(Eq u x))(label_eq:derives G(Eq a(w 6)))
 (use:forall K f W R z A,ext G K f->derives K(graph W R z A)->derives K(entry A W Zero(rn f n)(rn f u)(rn f a)(rn f(w 7))(rn f oh))->derives K(rename_formula f Y)):derives G Y.
Proof.
 eapply(at_depth_with_raw G X Z P w Q U D V T oh th N E b n x u a Y granted st0 Nsmall term_eq label_eq).
 intros K f W R bound A mv _ ranked row;exact(use K f W R(Succ bound)A mv ranked row).
Qed.
Theorem operand G X Z P w Q U D V T oh th N E b c n x t l u a T0 g h Y
 (granted:derives G(facts X Z P w Q U D V T oh th))(data:derives G(contents X Z P w N E b c n x t l u a T0 g h))
 (term_eq:derives G(Eq u x))(label_eq:derives G(Eq a(w 6)))
 (use:forall K f W R z A,ext G K f->derives K(graph W R z A)->derives K(entry A W Zero(rn f n)(rn f u)(rn f a)(rn f(w 7))(rn f oh))->derives K(rename_formula f Y)):derives G Y.
Proof.
 pose(pos:=and_right _ _ _ (and_left _ _ _ data)).
 eapply(at_depth G X Z P w Q U D V T oh th N E b n x u a Y granted (and_right _ _ _ (and_left _ _ _ pos))).
 - eapply(ArithmeticRankStampNodes.visible G (obs X) N E t T0 0);field(and_right _ _ _ data).
 - exact term_eq.
 - exact label_eq.
 - exact use.
Qed.
End ArithmeticDevelopedSelectedZero.
Print Assumptions ArithmeticDevelopedSelectedZero.operand.
