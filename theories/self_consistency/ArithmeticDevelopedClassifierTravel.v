(** Transport the classifier and its synchronized component history along
    the actual registered prefix of the copied argument. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticDigitSubstitution
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations
 ArithmeticOffsetShiftProgram ArithmeticOffsetSubstitutionCarrier ArithmeticCountedModelCarrier ArithmeticDevelopedQueryPath ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply
 ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticDevelopedPrefixState ArithmeticDevelopedPrefixWitness ArithmeticDevelopedClassifierHistory ArithmeticDevelopedClassifierHistoryStep ArithmeticDevelopedClassifierOffsets ArithmeticDevelopedPrefixTravel
 ArithmeticDevelopedParametricOffsets ArithmeticDevelopedPrefixAdvance ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedPrefixInitial ArithmeticFusedIndexedProductStart ArithmeticFusedPathClosure ArithmeticDiscreteOrder ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticDevelopedClassifierTravel.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation bank:=ArithmeticDevelopedPrefixState.bank. Local Abbreviation tab:=ArithmeticDevelopedClassifierHistory.tables.
Local Abbreviation res:=ArithmeticDevelopedClassifierHistory.witness. Local Abbreviation obs q w N H V T j root n t:=(res(tab q w N H V T j root)n t).
Local Abbreviation reamount:=ArithmeticTypingOffsetReamount.at_amount. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation width:=ArithmeticFusedOccurrenceCopyOffsetEdge.size.
Local Abbreviation observer:=ArithmeticDevelopedNormalObserver.observer. Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Definition cast G z n m t(e:derives G(Eq n m))(data:derives G(res z n t)):derives G(res z m t).
Proof.
 pose(k:=eq_subst G n m(res(ren S z)(Var 0)(shift_term t))e);unfold inst in k;rewrite !ArithmeticDevelopedClassifierHistory.witness_sub,!instantiate_shift_term in k.
 match type of k with derives _ (res ?z1 _ _) -> derives _ (res ?z2 _ _) =>
 rewrite (ArithmeticDevelopedClassifierHistory.witness_ext z1 z _ _ (fun i _=>instantiate_shift_term _ _)),(ArithmeticDevelopedClassifierHistory.witness_ext z2 z _ _ (fun i _=>instantiate_shift_term _ _)) in k end;exact(k data).
Qed.
Local Abbreviation available:=ArithmeticDevelopedPrefixTravel.available.
Definition at_mark G p q w j N H V T X D K R Z Y U L root s
 (r:observer G p R Z Y U L)(budget:derives G(available p q w))(m:derives G(bank q w j N H V T X D K))(fit:room G p s)
 (op:derives G(shift p s))(old:derives G(obs q w N H V T j root(s 0)(s 1))):derives G(obs q w N H V T j root(s 3)(s 4)).
Proof.
 eapply(ArithmeticDevelopedPrefixTravel.at_recorded_edge G p q w j N H V T X D K R Z Y U L s _ r budget m fit op).
 intros J f I more Q money cut depth bv en offset;rewrite ArithmeticDevelopedClassifierHistoryStep.obs_ren.
 eapply(cast J _ (Add(rn f(s 0))(rn f(s 6)))(rn f(s 3))(rn f(s 4))(symmetry _ _ _ en)).
 exact(ArithmeticDevelopedClassifierHistoryStep.at_edge J Q(rn f w)(rn f j)(rn f N)(rn f H)(rn f V)(rn f T)(rn f X)(rn f D)(rn f K)(rn f root)(rn f(s 0))(rn f(s 5))(rn f(s 1))(rn f(s 4))
 money cut depth bv ltac:(lift more old ArithmeticDevelopedClassifierHistoryStep.obs_ren) offset).
Qed.
Theorem along G p q w j N H V T X D K root n arg tag m v a
 (budget:derives G(available p q w))(money:derives G(bank q w j N H V T X D K))(start:bounds G p n arg tag)(stop:bounds G p m v a)
 (history:derives G(path p(key n arg tag)(key m v a)))(old:derives G(obs q w N H V T j root n arg)):derives G(obs q w N H V T j root m v).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R Z Y U L move reader.
 rewrite ArithmeticDevelopedClassifierHistoryStep.obs_ren;pose(Q:=qr f q);pose(P:=ren f p);pose(z:=tab Q(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f j)(rn f root)).
 change(derives J(res z(rn f m)(rn f v)));rewrite <-(ArithmeticDevelopedClassifierHistory.value z(rn f m)(rn f v)(rn f a)).
 eapply(ArithmeticDevelopedParametricOffsets.along J 13 ArithmeticDevelopedClassifierHistory.template z P(rn f n)(rn f arg)(rn f tag)(rn f m)(rn f v)(rn f a)ArithmeticDevelopedClassifierHistory.small).
 - destruct start as [[bc bt] bl];unfold P;split;[split|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(move _ bc)|exact(move _ bt)|exact(move _ bl)].
 - destruct stop as [[bc bt] bl];unfold P;split;[split|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(move _ bc)|exact(move _ bt)|exact(move _ bl)].
 - pose proof(move _ history)as v0;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in v0;exact v0.
 - rewrite ArithmeticDevelopedClassifierHistory.value;lift move old ArithmeticDevelopedClassifierHistoryStep.obs_ren.
 - intros B g s ext fit op prior;rewrite ArithmeticDevelopedClassifierHistory.value in prior|-*.
   assert(ze:forall i,i<13->ren g z i=tab(qr g Q)(rn g(rn f w))(rn g(rn f N))(rn g(rn f H))(rn g(rn f V))(rn g(rn f T))(rn g(rn f j))(rn g(rn f root))i)by(intros;apply ArithmeticDevelopedClassifierHistory.tables_ren).
   rewrite(ArithmeticDevelopedClassifierHistory.witness_ext _ _ (s 0)(s 1) ze)in prior;rewrite(ArithmeticDevelopedClassifierHistory.witness_ext _ _ (s 3)(s 4) ze).
   pose proof(move _ budget)as b0;rewrite ArithmeticDevelopedPrefixTravel.available_ren in b0.
   pose proof(move _ money)as m0;rewrite ArithmeticDevelopedPrefixAdvance.bank_ren in m0.
   eapply(at_mark B(ren g P)(qr g Q)_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ ext reader));
   [lift ext b0 ArithmeticDevelopedPrefixTravel.available_ren|lift ext m0 ArithmeticDevelopedPrefixAdvance.bank_ren|exact fit|exact op|exact prior].
Qed.
Local Abbreviation vertex:=ArithmeticDevelopedClassifierOffsets.vertex.
Local Abbreviation trajectory:=ArithmeticDevelopedClassifierOffsets.path.
Local Abbreviation node:=ArithmeticFusedIndexedProductStart.node_size. Local Abbreviation sorts:=ArithmeticFusedIndexedProductStart.sort_size.
Theorem initial G q w j H T X D K n arg cod s l b
 (mq:derives G(bank q w j(node q w)H(sorts q w)T X D K))(space:derives G(Le w(low q)))
 (old:derives G(ArithmeticDevelopedPrefixInitial.start q w n arg cod s l b j)):
 derives G(obs q w(node q w)H(sorts q w)T j(vertex n arg cod s l b)n arg).
Proof.
 pose(m:=and_left _ _ _ mq).
 pose(u:=transitive _ _ _ _ space(transitive _ _ _ _ (ArithmeticTypingOffsetModels.source_input_bound _ _ m)
 (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m)))).
 eapply(ArithmeticDevelopedClassifierHistory.pack G _ _ _ (ArithmeticDevelopedPrefixAdvance.slots cod s l b)).
 - intros [|[|[|[|i]]]] ix;try lia. all:cbn[ArithmeticDevelopedPrefixAdvance.slots nth];eapply transitive;[|exact u];field old.
 - rewrite ArithmeticDevelopedClassifierHistory.as_state;apply and_intro;[exact(ArithmeticDevelopedPrefixInitial.initial_state G q w j H T X D K n arg cod s l b mq old)|].
   apply ArithmeticFusedPathClosure.identity,ArithmeticDevelopedClassifierOffsets.room.
   all:eapply transitive;[|exact u];first[field old|eapply transitive;[apply successor_right,reflexive|field old]].
Qed.
Record certificate G start stop:=Certificate{
 width_of:term; syntax_of:term; table_of:term;
 raw_model:derives G(ArithmeticCheckerFacts.model width_of syntax_of(Succ width_of));
 offset_model:derives G(ArithmeticOffsetShiftProgram.model width_of syntax_of(Succ width_of)table_of(Succ width_of));
 history:derives G(trajectory width_of table_of start stop)
}.
Definition moved G start stop J f (move:mv G J f)(data:certificate G start stop):certificate J(rn f start)(rn f stop).
Proof.
 destruct data as [W R O raw off tr];refine(Certificate J _ _ (rn f W)(rn f R)(rn f O)_ _ _);
 [lift move raw ArithmeticCheckerFacts.model_rename|lift move off ArithmeticOffsetShiftProgram.model_rename|lift move tr ArithmeticDevelopedClassifierOffsets.path_ren].
Qed.
End ArithmeticDevelopedClassifierTravel.
Print Assumptions ArithmeticDevelopedClassifierTravel.along.
