(** A zero-cap mark may start in any ranked checker. A single registered
    offset brings it into the path observer using scope at the destination. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankStampShiftSupply ArithmeticRankedOffsetSupply ArithmeticDevelopedNormalClass
 ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply ArithmeticUniformStampObservers ArithmeticUniformRankedNodes
 ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticDevelopedObservedNode ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedZeroOriginOffset.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation W:=ArithmeticFusedOccurrenceCopyOffsetEdge.base.
Local Abbreviation cap:=ArithmeticDevelopedNormalObserver.carrier. Local Abbreviation bank:=ArithmeticDevelopedNormalObserver.observer.
Local Abbreviation rank_model:=ArithmeticRankedRedexProgram.model. Local Abbreviation mark:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation size:=ArithmeticRankStampShiftSupply.size. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation offset:=ArithmeticFusedOccurrenceCopyOffsetEdge.edge. Local Abbreviation normal:=ArithmeticDevelopedNormalClass.normal.
Theorem into G p R Z Y U T V F bound table n t l g h k amount m u d a b (store:bank G p R Z Y U T)
 (machine:derives G(ArithmeticUniformStampObservers.models p))(original:derives G(rank_model V F bound table))(zero:derives G(mark table V Zero n t l g h))
 (edge:derives G(offset p k amount t u))(target:derives G(ArithmeticRankedRedexCases.entry(pars p)d m u l a b)):derives G(normal(cap p)Z m u l).
Proof.
 pose(sc:=ArithmeticDevelopedNormalObserver.scope G p R Z Y U T d m u l a b store machine target).
 pose(op:=ArithmeticFusedOccurrenceCopyOffsetEdge.read G p k amount t u Y U
 (ArithmeticDevelopedNormalObserver.raw_bound _ _ _ _ _ _ _ store)(ArithmeticDevelopedNormalObserver.offset_bound _ _ _ _ _ _ _ store)
 (ArithmeticDevelopedNormalObserver.offset_raw _ _ _ _ _ _ _ store)(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ store)edge).
 eapply(ArithmeticDevelopedNormalSupply.rank_table G(size V(W p))R(Succ(W p)));intros J f A move fresh.
 pose(b1:=ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ move store).
 pose proof(move _ sc)as sc0;rewrite ArithmeticCheckerFacts.fact_rename in sc0;cbn[rename_term]in sc0;rewrite ArithmeticDevelopedNormalSupply.width_ren in sc0.
 pose proof(move _ op)as o;rewrite ArithmeticOffsetShiftProgram.fact_rename in o;cbn[rename_term]in o;rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren in o.
 cbn[rename_term]in fresh;rewrite ArithmeticRankStampShiftSupply.size_rename,ArithmeticDevelopedNormalSupply.width_ren in fresh.
 pose(v:=ArithmeticRankedOffsetSupply.observed J(rn f V)(rn f table)(rn f F)(rn f bound)(W(ren f p))(rn f R)A _ (rn f U)(rn f Y)
 Zero(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)(rn f k)(rn f amount)(rn f m)(rn f u)
 ltac:(lift move original ArithmeticRankedRedexProgram.model_rename)ltac:(lift move zero ArithmeticRankedRedexProgram.fact_rename)
 (ArithmeticDevelopedNormalObserver.source_raw _ _ _ _ _ _ _ b1)fresh(ArithmeticDevelopedNormalObserver.offsets _ _ _ _ _ _ _ b1)o sc0).
 rewrite ArithmeticDevelopedNormalClass.normal_ren,ArithmeticDevelopedNormalSupply.carrier_ren.
 eapply(ArithmeticDevelopedNormalClass.pack J _ _ _ _ _ (rn f g)(rn f h));eapply(ArithmeticDevelopedNormalObserver.shrink J(ren f p)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T) _ _ _ A _ _ _ _ _ b1 fresh v sc0).
 rewrite <-ArithmeticUniformStampObservers.rank_ren;exact(move _ (ArithmeticRankedCompactRows.field G(pars p)d m u l a b 3 target)).
Qed.
Theorem observed G p R Z Y U T V F bound table n t l g h k amount m u (store:bank G p R Z Y U T)
 (machine:derives G(ArithmeticUniformStampObservers.models p))(original:derives G(rank_model V F bound table))(zero:derives G(mark table V Zero n t l g h))
 (edge:derives G(offset p k amount t u))(target:derives G(ArithmeticDevelopedObservedNode.now p m u l)):derives G(normal(cap p)Z m u l).
Proof.
 eapply(ArithmeticDevelopedObservedNode.open_node G p m u l _ target);intros J f d a b mv row.
 rewrite ArithmeticDevelopedNormalClass.normal_ren,ArithmeticDevelopedNormalSupply.carrier_ren.
 eapply(into J(ren f p)(rn f R)(rn f Z)(rn f Y)(rn f U)(rn f T)(rn f V)(rn f F)(rn f bound)(rn f table)(rn f n)(rn f t)(rn f l)(rn f g)(rn f h)(rn f k)(rn f amount)(rn f m)(rn f u)d a b
 (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv store));[lift mv machine ArithmeticUniformStampObservers.models_ren|lift mv original ArithmeticRankedRedexProgram.model_rename|lift mv zero ArithmeticRankedRedexProgram.fact_rename|lift mv edge ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren|exact row].
Qed.
End ArithmeticDevelopedZeroOriginOffset.
Print Assumptions ArithmeticDevelopedZeroOriginOffset.observed.
