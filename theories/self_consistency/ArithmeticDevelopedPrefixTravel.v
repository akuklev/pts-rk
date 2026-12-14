(** Iterate the classifier square over the actual registered prefix.
    The bounded induction follows the physical argument and mark while
    the open classifier stays in the same two reduction tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticDigitSubstitution
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations
 ArithmeticOffsetShiftProgram ArithmeticOffsetSubstitutionCarrier ArithmeticCountedModelCarrier ArithmeticDevelopedQueryPath ArithmeticDevelopedNormalObserver ArithmeticDevelopedNormalSupply
 ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticDevelopedPrefixState ArithmeticDevelopedPrefixWitness
 ArithmeticDevelopedParametricOffsets ArithmeticDevelopedPrefixAdvance ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedOffsetInduction ArithmeticFusedOccurrenceCopyTree
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticDevelopedPrefixTravel.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation bank:=ArithmeticDevelopedPrefixState.bank. Local Abbreviation tab:=ArithmeticDevelopedPrefixWitness.tables.
Local Abbreviation res:=ArithmeticDevelopedPrefixWitness.witness. Local Abbreviation obs q w N H V T j n t:=(res(tab q w N H V T j)n t).
Local Abbreviation reamount:=ArithmeticTypingOffsetReamount.at_amount. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation width:=ArithmeticFusedOccurrenceCopyOffsetEdge.size.
Local Abbreviation observer:=ArithmeticDevelopedNormalObserver.observer. Local Abbreviation shift:=ArithmeticDevelopedQueryPath.shift.
Local Abbreviation room:=ArithmeticDevelopedQueryPath.room. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation bounds:=ArithmeticDevelopedOffsetInduction.bounds. Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Definition cast G z n m t(e:derives G(Eq n m))(data:derives G(res z n t)):derives G(res z m t).
Proof.
 pose(k:=eq_subst G n m(res(ren S z)(Var 0)(shift_term t))e);unfold inst in k;rewrite !ArithmeticDevelopedPrefixWitness.witness_sub,!instantiate_shift_term in k.
 match type of k with derives _ (res ?z1 _ _) -> derives _ (res ?z2 _ _) =>
 rewrite (ArithmeticDevelopedPrefixWitness.witness_ext z1 z _ _ (fun i _=>instantiate_shift_term _ _)),(ArithmeticDevelopedPrefixWitness.witness_ext z2 z _ _ (fun i _=>instantiate_shift_term _ _)) in k end;exact(k data).
Qed.
Definition available p q w:=And(Le(width p)(low q))(And(Le(rank p)(amt q))(Le(Succ(rank p))w)).
Lemma available_ren p q w f:rename_formula f(available p q w)=available(ren f p)(qr f q)(rn f w).
Proof. unfold available;cbn[rename_formula rename_term];rewrite ArithmeticFusedOccurrenceCopyOffsetEdge.size_ren,ArithmeticUniformStampObservers.rank_ren;reflexivity. Qed.
(** Decode one recorded physical edge in a typing-offset workspace with
    its own amount. The returned table still has the original observers. *)
Definition at_recorded_edge G p q w j N H V T X D K R Z Y U L s A
 (r:observer G p R Z Y U L)(budget:derives G(available p q w))(m:derives G(bank q w j N H V T X D K))(fit:room G p s)
 (op:derives G(shift p s))
 (go:forall J f I,mv G J f->let Q:=reamount(qr f q)(rn f(s 6))I in
 derives J(bank Q(rn f w)(rn f j)(rn f N)(rn f H)(rn f V)(rn f T)(rn f X)(rn f D)(rn f K))->
 derives J(Le(rn f(s 5))(rn f(s 0)))->derives J(Le(Succ(Add(rn f(s 0))(rn f(s 6))))(rn f w))->derives J(Le(rn f(s 4))(rn f w))->
 derives J(Eq(rn f(s 3))(Add(rn f(s 0))(rn f(s 6))))->
 derives J(ArithmeticTypingOffsetOrigin.offset Q(rn f(s 5))(rn f(s 6))(rn f(s 1))(rn f(s 4)))->derives J(rename_formula f A)):derives G A.
Proof.
 destruct r as [_ _ mr mt br bt _].
 pose(raw:=ArithmeticFusedOccurrenceCopyOffsetEdge.read G p(s 5)(s 6)(s 1)(s 4)Y U br bt mr mt (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ op)))).
 pose(mq:=and_left _ _ _ m);pose(e:=and_left _ _ _ op);pose(k:=and_left _ _ _ (and_right _ _ _ op)).
 pose(limits:=and_right _ _ _ budget);pose(bW:=and_right _ _ _ limits).
 pose(bd:=transitive _ _ _ _ (fit 6 ltac:(repeat constructor))(and_left _ _ _ limits)).
 pose(step:=ArithmeticCountedModelCarrier.offset G(width p)Y U _ _ _ (s 5)(s 6)(s 1)(s 4)
 (transitive _ _ _ _ (and_left _ _ _ budget)(transitive _ _ _ _ (ArithmeticTypingOffsetModels.source_input_bound _ _ mq)
 (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ mq)))) mr
 (ArithmeticTypingOffsetOperations.offset_original _ _ mq)mt(ArithmeticTypingOffsetOperations.offset_model _ _ mq)raw).
 assert(depth:derives G(Le(Succ(Add(s 0)(s 6)))w)).
 { eapply left_equality;[apply successor;exact e|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;apply(fit 3);repeat constructor|exact bW]]. }
 assert(bv:derives G(Le(s 4)w)).
 { eapply transitive;[apply(fit 4);repeat constructor|eapply transitive;[eapply successor_right;apply reflexive|exact bW]]. }
 eapply ex_elim;[exact(ArithmeticTypingOffsetReamount.construct G q(s 6)mq bd)|].
 match goal with |-derives (?A::?B) _=>pose(ext:=ArithmeticSourceModelWitnesses.under_binder G A);pose(mm:=and_right _ _ _ (here B A))end.
 pose proof(ext _ m)as money;rewrite ArithmeticDevelopedPrefixAdvance.bank_ren in money.
 eapply(go _ S(Var 0)ext);[apply and_intro;[exact mm|exact(and_right _ _ _ money)]|exact(ext _ k)|exact(ext _ depth)|exact(ext _ bv)|exact(ext _ e)|].
 pose proof(ext _ step)as moved;rewrite ArithmeticOffsetShiftProgram.fact_rename in moved;exact moved.
Qed.
Definition at_mark G p q w j N H V T X D K R Z Y U L s
 (r:observer G p R Z Y U L)(budget:derives G(available p q w))(m:derives G(bank q w j N H V T X D K))(fit:room G p s)
 (op:derives G(shift p s))(old:derives G(obs q w N H V T j(s 0)(s 1))):derives G(obs q w N H V T j(s 3)(s 4)).
Proof.
 eapply(at_recorded_edge G p q w j N H V T X D K R Z Y U L s _ r budget m fit op).
 intros J f I more Q money cut depth bv en offset;rewrite ArithmeticDevelopedPrefixAdvance.obs_ren.
 eapply(cast J _ (Add(rn f(s 0))(rn f(s 6)))(rn f(s 3))(rn f(s 4))(symmetry _ _ _ en)).
 exact(ArithmeticDevelopedPrefixAdvance.at_edge J Q(rn f w)(rn f j)(rn f N)(rn f H)(rn f V)(rn f T)(rn f X)(rn f D)(rn f K)(rn f(s 0))(rn f(s 5))(rn f(s 1))(rn f(s 4))
 money cut depth bv ltac:(lift more old ArithmeticDevelopedPrefixAdvance.obs_ren) offset).
Qed.
Theorem along G p q w j N H V T X D K n arg tag m v a
 (budget:derives G(available p q w))(money:derives G(bank q w j N H V T X D K))(start:bounds G p n arg tag)(stop:bounds G p m v a)
 (history:derives G(path p(key n arg tag)(key m v a)))(old:derives G(obs q w N H V T j n arg)):derives G(obs q w N H V T j m v).
Proof.
 eapply(ArithmeticDevelopedNormalSupply.fresh G p);intros J f R Z Y U L move reader.
 rewrite ArithmeticDevelopedPrefixAdvance.obs_ren;pose(Q:=qr f q);pose(P:=ren f p);pose(z:=tab Q(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f j)).
 change(derives J(res z(rn f m)(rn f v)));rewrite <-(ArithmeticDevelopedPrefixWitness.value z(rn f m)(rn f v)(rn f a)).
 eapply(ArithmeticDevelopedParametricOffsets.along J 11 ArithmeticDevelopedPrefixWitness.template z P(rn f n)(rn f arg)(rn f tag)(rn f m)(rn f v)(rn f a)ArithmeticDevelopedPrefixWitness.small).
 - destruct start as [[bc bt] bl];unfold P;split;[split|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(move _ bc)|exact(move _ bt)|exact(move _ bl)].
 - destruct stop as [[bc bt] bl];unfold P;split;[split|];rewrite <-ArithmeticUniformStampObservers.rank_ren;first[exact(move _ bc)|exact(move _ bt)|exact(move _ bl)].
 - pose proof(move _ history)as v0;rewrite ArithmeticDevelopedOffsetPrefix.path_ren,!ArithmeticFusedOccurrenceCopyTree.key_ren in v0;exact v0.
 - rewrite ArithmeticDevelopedPrefixWitness.value;lift move old ArithmeticDevelopedPrefixAdvance.obs_ren.
 - intros B g s ext fit op prior;rewrite ArithmeticDevelopedPrefixWitness.value in prior|-*.
   assert(ze:forall i,i<11->ren g z i=tab(qr g Q)(rn g(rn f w))(rn g(rn f N))(rn g(rn f H))(rn g(rn f V))(rn g(rn f T))(rn g(rn f j))i)by(intros;apply ArithmeticDevelopedPrefixAdvance.tables_ren).
   rewrite(ArithmeticDevelopedPrefixWitness.witness_ext _ _ (s 0)(s 1) ze)in prior;rewrite(ArithmeticDevelopedPrefixWitness.witness_ext _ _ (s 3)(s 4) ze).
   pose proof(move _ budget)as b0;rewrite available_ren in b0.
   pose proof(move _ money)as m0;rewrite ArithmeticDevelopedPrefixAdvance.bank_ren in m0.
   eapply(at_mark B(ren g P)(qr g Q)_ _ _ _ _ _ _ _ _ _ _ _ _ _ s (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ ext reader));
   [lift ext b0 available_ren|lift ext m0 ArithmeticDevelopedPrefixAdvance.bank_ren|exact fit|exact op|exact prior].
Qed.
End ArithmeticDevelopedPrefixTravel.
Print Assumptions ArithmeticDevelopedPrefixTravel.along.
