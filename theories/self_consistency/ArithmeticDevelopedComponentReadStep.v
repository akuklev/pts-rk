(** Offset an independently read component and its normal endpoint
    together. The actual standard count is preserved in the source table
    and the endpoint still fits the original shape envelope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticBinaryConstructors
 ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax ArithmeticWorkerBodyRankOneResult ArithmeticFusedPathAnnotation
 ArithmeticFusedIndexedApplicationSquare ArithmeticFusedIndexedApplicationCost ArithmeticStandardRecoveryCapacity ArithmeticStandardOffsetSetup
 ArithmeticDevelopedPrefixState ArithmeticDevelopedPrefixAdvance ArithmeticDevelopedComponentRead ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin
 ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOperations ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetShiftTotality ArithmeticTypingOffsetWitnessView ArithmeticDevelopedCallerInsertion ArithmeticStandardOffsetSyntax ArithmeticOffsetShiftProgram.
Module ArithmeticDevelopedComponentReadStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation amt:=ArithmeticTypingOffsetParameters.amount. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation os:=ArithmeticTypingOffsetParameters.offset_bound. Local Abbreviation ot:=ArithmeticTypingOffsetParameters.offset_table. Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code. Local Abbreviation pool w:=(Add w(code w)). Local Abbreviation size w:=(ArithmeticScopeCarrier.scope_limit(pool w)).
Local Abbreviation bank:=ArithmeticDevelopedPrefixState.bank. Local Abbreviation point:=ArithmeticDevelopedComponentRead.point. Local Abbreviation reach:=ArithmeticDevelopedComponentRead.reach.
Definition extra q w:=Le(ArithmeticRawNormalRecoverySyntax.limit(size w))(low q).
Lemma extra_ren q w f:rename_formula f(extra q w)=extra(qr f q)(rn f w).
Proof. unfold extra;cbn[rename_formula];rewrite ArithmeticRawNormalRecoverySyntax.limit_rename,ArithmeticScopeCarrier.scope_limit_rename;cbn[rename_term];rewrite ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Definition pack_edge G q w j N H V T X D K n k d t a z b
 (m:derives G(bank q w j N H V T X D K))(fund:derives G(extra q w))(cut:derives G(Le k n))(amount:derives G(Le d(amt q)))
 (depth:derives G(Le(Add n d)w))(bound:derives G(Le a w))(old:derives G(point q w N H V T n t j z))
 (src:derives G(off q k d t a))(out:derives G(off q k d z b)):derives G(reach q w N H V T(Add n d)a j).
Proof.
 pose(mq:=and_left _ _ _ m). pose(shape:=and_left _ _ _ old). pose(normal:=and_left _ _ _ shape).
 assert(hroom:derives G(Le(invoke Scope[w;code w])(size w))).
 { unfold ArithmeticScopeCarrier.scope_limit,invoke;cbn[tuple_term];repeat first[apply reflexive|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 pose(new:=ArithmeticFusedPathAnnotation.after G q w N H V T n k d z b(size w)mq ltac:(field m)normal(and_left _ _ _ (and_right _ _ _ shape))cut amount out depth hroom ltac:(field m)fund).
 pose(width:=ArithmeticFusedIndexedApplicationSquare.width(pool w)j);pose(to_width:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G w(code w))(ArithmeticFusedIndexedApplicationSquare.price G(pool w)j)).
 assert(ready:derives G(ArithmeticFusedIndexedApplicationSquare.room q(pool w)j))by(field m).
 assert(cost:derives G(Le(ArithmeticStandardRecoveryCapacity.limit(Add n d)a j)(ArithmeticStandardOffsetSetup.src_bound(sp q)))).
 { eapply transitive;[eapply(ArithmeticStandardRecoveryCapacity.tower_bound G width);[exact(transitive _ _ _ _ depth to_width)|exact(transitive _ _ _ _ bound to_width)|apply ArithmeticFusedIndexedApplicationSquare.cost_price]|field ready]. }
 apply(ArithmeticDevelopedComponentRead.store G q w N H V T(Add n d)a j b);apply and_intro;[exact new|].
 eapply(ArithmeticFusedIndexedApplicationCost.edge_at G q D K n k d t j z a b mq);[field m|field m|exact cut|exact(transitive _ _ _ _ amount(ArithmeticTypingOffsetSetup.amount_capacity _ _ mq))|
 exact(ArithmeticFusedPathAnnotation.scope G q n z mq normal)|exact(and_right _ _ _ old)|exact src|exact out|exact cost].
Qed.
Definition image G q n k d z(m:derives G(cfg q))(cut:derives G(Le k n))(amount:derives G(Le d(amt q)))(normal:derives G(ArithmeticFusedPathAnnotation.normal q n z)):
 derives G(ArithmeticTypingOffsetWitnessView.view(os q)(ot q)d k z).
Proof.
 eapply(ArithmeticTypingOffsetWitnessView.project G(os q)(ot q)d n k z).
 eapply(ArithmeticOffsetShiftTotality.shift_total G _ _ _ _ _ d n k z (ArithmeticTypingOffsetModels.input_original _ _ m)
 (ArithmeticTypingOffsetOperations.offset_original _ _ m)(ArithmeticTypingOffsetOperations.offset_model _ _ m)
 (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m))
 (transitive _ _ _ _ amount(ArithmeticTypingOffsetModels.amount_input_bound _ _ m))cut(ArithmeticFusedPathAnnotation.scope G q n z m normal)).
Qed.
Theorem at_edge G q w j N H V T X D K n k d t a
 (m:derives G(bank q w j N H V T X D K))(fund:derives G(extra q w))(cut:derives G(Le k n))(amount:derives G(Le d(amt q)))
 (depth:derives G(Le(Add n d)w))(bound:derives G(Le a w))(old:derives G(reach q w N H V T n t j))(src:derives G(off q k d t a)):derives G(reach q w N H V T(Add n d)a j).
Proof.
 eapply(ArithmeticDevelopedComponentRead.open_read G q w N H V T n t j _ old);intros J f z move row;rewrite ArithmeticDevelopedComponentRead.reach_ren.
 pose(Q:=qr f q). pose proof(move _ m)as bank0;rewrite ArithmeticDevelopedPrefixAdvance.bank_ren in bank0.
 pose(pos:=image J Q(rn f n)(rn f k)(rn f d)z(and_left _ _ _ bank0)(move _ cut)(move _ amount)(and_left _ _ _ (and_left _ _ _ row))).
 eapply(ArithmeticDevelopedCallerInsertion.open_image J(os Q)(ot Q)(rn f d)(rn f k)z _ pos);intros B g v more ov;rewrite ArithmeticDevelopedComponentRead.reach_ren.
 eapply(pack_edge B(qr g Q)_ _ _ _ _ _(rn g(rn f X))(rn g(rn f D))(rn g(rn f K))(rn g(rn f n))(rn g(rn f k))(rn g(rn f d))(rn g(rn f t))(rn g(rn f a))(rn g z)v);
 [lift more bank0 ArithmeticDevelopedPrefixAdvance.bank_ren| |exact(more _ (move _ cut))|exact(more _ (move _ amount))|exact(more _ (move _ depth))|exact(more _ (move _ bound))|
 lift more row ArithmeticDevelopedComponentRead.point_ren| |exact ov].
 - pose proof(move _ fund)as f0;rewrite extra_ren in f0;lift more f0 extra_ren.
 - pose proof(move _ src)as s0;rewrite ArithmeticTypingOffsetOrigin.offset_rename in s0;lift more s0 ArithmeticTypingOffsetOrigin.offset_rename.
Qed.
End ArithmeticDevelopedComponentReadStep.
Print Assumptions ArithmeticDevelopedComponentReadStep.at_edge.
