(** The lifted operand at a retained binder is the unique scoped offset
    of the original argument. Its size is charged to the original input,
    independently of the size of the table in which the offset was found. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftProgram
 ArithmeticOffsetShiftOutputSyntax ArithmeticOffsetShiftTotality ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetScopedFunctionality
 ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetOrigin ArithmeticFixedOriginOperations ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicVariableDepth ArithmeticAdditionCancellation.
Module ArithmeticFusedBinderOffsetPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation scope:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation expn:=ArithmeticOffsetShiftEnvelopes.exponent. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Import EAProofTactics.ProjectField.
Definition envelope G n d t W (hn:derives G(Le n W))(hd:derives G(Le d W))(ht:derives G(Le t W)):
 derives G(Le(Exp(expn d n t))(iterate 21 W)).
Proof.
 pose(vals:=fun j:nat=>match j with 0=>d|1=>n|_=>t end).
 exact(expression_bound (Exp(expn(Var 0)(Var 1)(Var 2))) G vals W
   ltac:(intros [|[|j]];first[exact hd|exact hn|exact ht])).
Qed.
Local Opaque iterate.
Theorem output G F n d t u W (mf:derives G(ArithmeticTypingOffsetSetup.conditions F))
 (fit:derives G(Le d(U.source_bound(O.substitutions F))))(sc:derives G(scope F n t))(row:derives G(off F Zero d t u))
 (hn:derives G(Le n W))(hd:derives G(Le d W))(ht:derives G(Le t W)):derives G(Le u(iterate 21 W)).
Proof.
 pose(ms:=ArithmeticTypingOffsetModels.substitution_conditions G F mf).
 pose(mc:=ArithmeticTypingOffsetModels.coherence_conditions G F mf).
 pose(cert:=ArithmeticOffsetShiftTotality.shift_total G _ _ (O.offset_bound F)(U.offset_syntax(O.substitutions F))(O.offset_table F)
 d n Zero t(ArithmeticTypingOffsetModels.input_original G F mf)(ArithmeticOffsetShiftCoherenceSetup.original_model G _ mc)
 (ArithmeticOffsetShiftCoherenceSetup.offset_model G _ mc)(U.offset_capacity G _ ms)fit(zero G n)sc).
 pose proof(renaming _ _ S ms)as ms';rewrite U.conditions_rename in ms'.
 pose proof(renaming _ _ S row)as row';rewrite ArithmeticTypingOffsetOrigin.offset_rename in row'.
 pose proof(renaming _ _ S sc)as sc';unfold scope in sc';rewrite fact_rename in sc'.
 pose proof(renaming _ _ S fit)as fit'. pose proof(renaming _ _ S (envelope G n d t W hn hd ht))as cap.
 cbn [rename_formula rename_term] in cap;rewrite ArithmeticOffsetShiftEnvelopes.exponent_rename,iterate_rename in cap.
 eapply ex_elim;[exact cert|];unfold shift_formula;cbn [rename_formula];rewrite iterate_rename.
 match goal with |-derives (?A::?L) _=>pose(data:=here L A)end.
 eapply left_equality;[eapply(ArithmeticOffsetScopedFunctionality.unique _ (U.rename_parameters S(O.substitutions F))(rn S n)Zero(rn S d)(rn S t)(Var 0)(rn S u));[apply under;exact ms'|apply under;exact fit'|apply zero|apply under;exact sc'|do 2 eapply and_right;exact data|apply under;exact row']|].
 eapply transitive;[exact(and_left _ _ _ data)|apply under;exact cap].
Qed.
Theorem at_point G Q F T A v r n k C D u V W (ready:derives G(cfg Q F T A v r))
 (point:derives G(pt Q F r n k C D u V))(age:derives G(ArithmeticFusedSymbolicVariableDepth.depth(r 0)k n))
 (nn:derives G(Le n(normal_bound Q)))(nw:derives G(Le n W))(root:derives G(Le(r 2)W)):derives G(Le u(iterate 21 W)).
Proof.
 pose(alloc:=and_left _ _ _(and_right _ _ _(and_right _ _ _ ready))). pose(mf:=and_left _ _ _ alloc).
 pose(orig:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ ready))))).
 pose(kn:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age).
 assert(nv:derives G(Le(normal_bound Q)v))by field ready.
 assert(fit:derives G(Le k(O.amount F))).
 { eapply transitive;[exact kn|eapply transitive;[exact nn|eapply transitive;[exact nv|]]].
   eapply transitive;[apply(increasing 347)|eapply and_left;do 2 eapply and_right;exact alloc]. }
 eapply(output G F(r 0)k(r 2)u W mf);[eapply transitive;[exact fit|exact(ArithmeticTypingOffsetModels.amount_input_bound G F mf)]| | | |eapply transitive;[exact kn|exact nw]|exact root].
 - exact(ArithmeticFixedOriginOperations.subject_scope G F(r 0)(r 1)(r 2)(r 3)mf(and_left _ _ _(and_left _ _ _ orig))).
 - exact(and_left _ _ _(and_right _ _ _(and_left _ _ _ point))).
 - eapply transitive;[eapply right_equality;[exact age|apply ArithmeticAdditionCancellation.extend_right]|exact nw].
Qed.
End ArithmeticFusedBinderOffsetPrice.
Print Assumptions ArithmeticFusedBinderOffsetPrice.at_point.
