(** Close the bounded classifier predicate under an insertion in the
    fixed tables. Its four existential fields are actual offset outputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticScopePolynomialRecovery ArithmeticScopeCarrier
 ArithmeticWorkerBodyRankOneResult ArithmeticFusedIndexedApplicationBudget ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticSubstitutionModelRecovery
 ArithmeticFusedPathAnnotation ArithmeticDevelopedInsertionShape ArithmeticDevelopedPrefixState ArithmeticDevelopedPrefixWitness ArithmeticDevelopedCallerInsertion
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedOccurrenceCopyOffsetEdge ArithmeticUniformStampObservers ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedPrefixAdvance.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation os:=ArithmeticTypingOffsetParameters.offset_bound.
Local Abbreviation ot:=ArithmeticTypingOffsetParameters.offset_table. Local Abbreviation bank:=ArithmeticDevelopedPrefixState.bank.
Local Abbreviation tab:=ArithmeticDevelopedPrefixWitness.tables. Local Abbreviation point:=ArithmeticDevelopedPrefixWitness.point.
Local Abbreviation res:=ArithmeticDevelopedPrefixWitness.witness. Local Abbreviation state:=ArithmeticDevelopedPrefixState.state.
Local Abbreviation pi:=(binary TPi). Local Abbreviation obs q w N H V T j n arg:=(res(tab q w N H V T j)n arg).
Lemma tables_ren q w N H V T j f i:rn f(tab q w N H V T j i)=tab(qr f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f j)i.
Proof. do 11(destruct i as [|i];[reflexivity|]);destruct i;reflexivity. Qed.
Lemma obs_ren q w N H V T j n arg f:rename_formula f(obs q w N H V T j n arg)=obs(qr f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f j)(rn f n)(rn f arg).
Proof. rewrite ArithmeticDevelopedPrefixWitness.witness_ren;apply ArithmeticDevelopedPrefixWitness.witness_ext;intros;apply tables_ren. Qed.
Lemma bank_ren q w j N H V T X D K f:rename_formula f(bank q w j N H V T X D K)=
 bank(qr f q)(rn f w)(rn f j)(rn f N)(rn f H)(rn f V)(rn f T)(rn f X)(rn f D)(rn f K).
Proof. unfold bank,ArithmeticDevelopedInsertionShape.cap;cbn[rename_formula];rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedPathAnnotation.models_ren,
 ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticFusedIndexedApplicationBudget.room_ren,
 model_rename,ArithmeticHeadPathProgram.model_rename,ArithmeticStandardProgram.model_rename;cbn[rename_term];rewrite !ArithmeticSubstitutionModelRecovery.size_rename;
 cbn[rename_term];rewrite !ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Definition slots c x l b(i:nat):=nth i[c;x;l;b]Zero.
Lemma state_ren q w N H V T n arg c x l b j f:rename_formula f(state q w N H V T n arg c x l b j)=
 state(qr f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f n)(rn f arg)(rn f c)(rn f x)(rn f l)(rn f b)(rn f j).
Proof.
 change (rename_formula f(point(tab q w N H V T j)n arg(slots c x l b))=point(tab(qr f q)(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f j))(rn f n)(rn f arg)(slots(rn f c)(rn f x)(rn f l)(rn f b))).
 rewrite ArithmeticDevelopedPrefixWitness.point_ren;apply ArithmeticDevelopedPrefixWitness.point_ext;[intros;apply tables_ren|intros [|[|[|[|i]]]] h;first[reflexivity|lia]].
Qed.
Definition output_bound G q k d a v(s:derives G(off q k d a v)):derives G(Le v(os q)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact(field_bound G(ot q)(Succ(os q))Shift[k;d;a;v]3 s). Qed.
Definition at_point G q w j N H V T X D K n k arg c s l b v
 (m:derives G(bank q w j N H V T X D K))(cut:derives G(Le k n))(depth:derives G(Le(Succ(Add n(amt q)))w))(bv:derives G(Le v w))
 (old:derives G(state q w N H V T n arg c s l b j))(physical:derives G(off q k(amt q)arg v)):
 derives G(obs q w N H V T j(Add n(amt q))v).
Proof.
 pose(inputs:=ArithmeticDevelopedPrefixState.inputs G q w N H V T n k arg c s l b j v(and_left _ _ _ m)cut old physical).
 eapply(ArithmeticDevelopedCallerInsertion.at_offset G q n k arg c s l b j v _ inputs);intros J f h x y z mv _ ch cx cy dl db.
 rewrite obs_ren;pose(Q:=qr f q).
 eapply(ArithmeticDevelopedPrefixWitness.pack J _ _ _ (slots h x y z)).
 - intros [|[|[|[|i]]]] i0;first[exact(output_bound J Q _ _ _ h ch)|exact(output_bound J Q _ _ _ x cx)|exact(output_bound J Q _ _ _ y dl)|exact(output_bound J Q _ _ _ z db)|lia].
 - rewrite ArithmeticDevelopedPrefixWitness.as_state;eapply(ArithmeticDevelopedPrefixState.at_offsets J Q(rn f w)(rn f N)(rn f H)(rn f V)(rn f T)(rn f X)(rn f D)(rn f K)
 (rn f n)(rn f k)(rn f arg)(rn f c)(rn f s)(rn f l)(rn f b)(rn f j)(rn f v) h x y z);
 [lift mv m bank_ren|exact(mv _ cut)|exact(mv _ depth)|exact(mv _ bv)|lift mv old state_ren|lift mv physical ArithmeticTypingOffsetOrigin.offset_rename|exact ch|exact cx|exact cy].
Qed.
Theorem at_edge G q w j N H V T X D K n k arg v
 (m:derives G(bank q w j N H V T X D K))(cut:derives G(Le k n))(depth:derives G(Le(Succ(Add n(amt q)))w))(bv:derives G(Le v w))
 (old:derives G(obs q w N H V T j n arg))(physical:derives G(off q k(amt q)arg v)):derives G(obs q w N H V T j(Add n(amt q))v).
Proof.
 eapply(ArithmeticDevelopedPrefixWitness.open_witness G _ n arg _ old);intros J f s mv at0;rewrite obs_ren.
 eapply(at_point J(qr f q)(rn f w)(rn f j)(rn f N)(rn f H)(rn f V)(rn f T)(rn f X)(rn f D)(rn f K)(rn f n)(rn f k)(rn f arg)(s 0)(s 1)(s 2)(s 3)(rn f v));
 [lift mv m bank_ren|exact(mv _ cut)|exact(mv _ depth)|exact(mv _ bv)| |lift mv physical ArithmeticTypingOffsetOrigin.offset_rename].
 rewrite <-ArithmeticDevelopedPrefixWitness.as_state.
 erewrite ArithmeticDevelopedPrefixWitness.point_ext;[exact at0|intros;symmetry;apply tables_ren|reflexivity].
Qed.
End ArithmeticDevelopedPrefixAdvance.
Print Assumptions ArithmeticDevelopedPrefixAdvance.at_edge.
