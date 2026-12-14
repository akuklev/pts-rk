(** Enter and leave the bounded prefix predicate with the original raw
    substitution and the genuine standard path to the product. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionCarrier ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport ArithmeticWorkerBodyRankOneResult
 ArithmeticFusedIndexedProductStart ArithmeticFusedIndexedApplicationSquare ArithmeticDevelopedInsertionShape ArithmeticDevelopedPrefixState
 ArithmeticDevelopedPrefixWitness ArithmeticDevelopedPrefixAdvance ArithmeticDevelopedPrefixTravel ArithmeticDevelopedInsertionModels
 ArithmeticStandardProgram ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedPrefixInitial.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation qr:=ArithmeticTypingOffsetParameters.rename_parameters. Local Abbreviation src q op xs:=(fact(ArithmeticTypingOffsetParameters.src_original q)(Succ(low q))op xs).
Local Abbreviation cfg:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation sp:=ArithmeticTypingOffsetParameters.standards.
Local Abbreviation path:=ArithmeticStandardOffsetSyntax.source. Local Abbreviation tab:=ArithmeticDevelopedPrefixWitness.tables.
Local Abbreviation res:=ArithmeticDevelopedPrefixWitness.witness. Local Abbreviation bank:=ArithmeticDevelopedPrefixState.bank.
Local Abbreviation small:=ArithmeticFusedIndexedProductStart.node_size. Local Abbreviation sorts:=ArithmeticFusedIndexedProductStart.sort_size.
Local Abbreviation state:=ArithmeticDevelopedPrefixState.state. Local Abbreviation slots:=ArithmeticDevelopedPrefixAdvance.slots.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation packet:=ArithmeticDevelopedInsertionModels.packet.
Definition start q w n arg cod s l b j:=And(src q Scope[n;arg])(And(src q Scope[Succ n;cod])(And(src q Scope[n;s])(And(src q Scope[n;pi l b])
 (And(src q Substitute[Zero;arg;cod;s])(And(path(sp q)n s j(pi l b))(And(Le(Succ n)w)(And(Le arg w)(And(Le cod w)(And(Le s w)(And(Le l w)(And(Le b w)(Le(pi l b)w)))))))))))).
Lemma start_ren q w n arg cod s l b j f:rename_formula f(start q w n arg cod s l b j)=start(qr f q)(rn f w)(rn f n)(rn f arg)(rn f cod)(rn f s)(rn f l)(rn f b)(rn f j).
Proof. unfold start;cbn[rename_formula];rewrite !fact_rename,ArithmeticStandardOffsetSyntax.source_rename;cbn[map rename_term];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Theorem initial_state G q w j H T X D K n arg cod s l b
 (mq:derives G(bank q w j(small q w)H(sorts q w)T X D K))(old:derives G(start q w n arg cod s l b j)):
 derives G(state q w(small q w)H(sorts q w)T n arg cod s l b j).
Proof.
 pose(m:=and_left _ _ _ mq);pose(aux:=and_left _ _ _ (and_right _ _ _ mq)).
 pose(N:=small q w);pose(V:=sorts q w).
 assert(bn:derives G(Le n w))by(eapply transitive;[eapply successor_right;apply reflexive|field old]).
 assert(nodes:derives G(ArithmeticTermNodesProgram.model N H))by(field aux).
 assert(support:derives G(ArithmeticWorkerBodySortSupport.model V T))by(field aux).
 pose(c:=ArithmeticDevelopedInsertionShape.seed G q w(Succ n)cod H T m nodes support ltac:(field old)ltac:(field old)ltac:(field old)).
 pose(p:=ArithmeticDevelopedInsertionShape.seed G q w n(pi l b)H T m nodes support ltac:(field old)bn ltac:(field old)).
 apply and_intro;[field old|apply and_intro;[exact(and_right _ _ _ c)|apply and_intro;[exact(and_right _ _ _ p)|]]].
   apply and_intro;[apply reflexive|apply and_intro;[|apply and_intro;[field old|apply and_intro;field old]]].
   eapply transitive;[|apply ArithmeticFusedIndexedApplicationSquare.price];eapply transitive;[field old|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Theorem enter G q w j H T X D K n arg cod s l b
 (mq:derives G(bank q w j(small q w)H(sorts q w)T X D K))(budget:derives G(Le w(low q)))(old:derives G(start q w n arg cod s l b j)):
 derives G(res(tab q w(small q w)H(sorts q w)T j)n arg).
Proof.
 pose(m:=and_left _ _ _ mq).
 pose(u:=transitive _ _ _ _ budget(transitive _ _ _ _ (ArithmeticTypingOffsetModels.source_input_bound _ _ m)
 (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ m)))).
 eapply(ArithmeticDevelopedPrefixWitness.pack G _ _ _ (slots cod s l b)).
 - intros [|[|[|[|i]]]] ix;try lia. all:cbn[slots nth];eapply transitive;[|exact u];field old.
 - rewrite ArithmeticDevelopedPrefixWitness.as_state;exact(initial_state G q w j H T X D K n arg cod s l b mq old).
Qed.
Definition leave G q w N H V T n arg cod s l b j (m:derives G(cfg q))(old:derives G(state q w N H V T n arg cod s l b j)):packet G n arg cod s l b j.
Proof.
 pose(c:=and_left _ _ _ (and_right _ _ _ old));pose(p:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old))).
 pose(sq:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old))).
 pose(t:=ArithmeticTypingOffsetSetup.source_original _ _ m);pose(ms:=ArithmeticTypingOffsetSetup.standard_conditions _ _ m).
 refine(ArithmeticDevelopedInsertionModels.Packet _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticStandardOffsetSetup.src_bound(sp q))(ArithmeticStandardOffsetSetup.src_bound(sp q))
 (ArithmeticStandardOffsetSetup.old_path_bound(sp q))(ArithmeticStandardOffsetSetup.old_standard_bound(sp q))
 (ArithmeticStandardOffsetSetup.src_original(sp q))(ArithmeticStandardOffsetSetup.src_aux(sp q))
 (ArithmeticStandardOffsetSetup.old_path_table(sp q))(ArithmeticStandardOffsetSetup.old_standard_table(sp q)) _ ltac:(field sq)).
 - eexists;eexists;split;[exact t|field old].
 - eexists;eexists;split;[exact t|field c].
 - eexists;eexists;split;[exact t|field sq].
 - eexists;eexists;split;[exact t|field p].
 - eexists;eexists;split;[exact t|field sq].
 - apply and_intro;[exact(ArithmeticStandardOffsetCarrier.source_model _ _ ms)|apply and_intro;[exact(ArithmeticStandardOffsetCarrier.source_auxiliary _ _ ms)|apply and_intro;[exact(ArithmeticStandardOffsetSetup.source_path _ _ ms)|exact(ArithmeticStandardOffsetSetup.source_standard _ _ ms)]]].
Defined.
End ArithmeticDevelopedPrefixInitial.
Print Assumptions ArithmeticDevelopedPrefixInitial.enter.
Print Assumptions ArithmeticDevelopedPrefixInitial.leave.
