(** A six-rule formation of the full tagged classifier when that original
    classifier is a universe. No agreement between independent source
    proof codes is needed, including when the formation ends in conversion. *)
From ManuscriptArithmeticElaboration Require Export SortOccurrence Funded.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticBoundedBlockMapping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Definition canonical q H K p i:=And(TagPackets.ready_formula q H p (U i) SubjectTags.zero_sort)
 (Funded.universal q K i).
Lemma canonical_sub q H K p i s:subst_formula s(canonical q H K p i)=canonical (subst_term s q)(subst_term s H)(subst_term s K)(subst_term s p)(subst_term s i).
Proof. unfold canonical;cbn[subst_formula];rewrite TagPackets.formula_sub,Funded.universal_sub;reflexivity. Qed.
Lemma canonical_ren q H K p i f:rename_formula f(canonical q H K p i)=canonical(rn f q)(rn f H)(rn f K)(rn f p)(rn f i).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,canonical_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Theorem at_sort G q R H S K p d D i T (tables:derives G(Allocation.models q R H S K))
 (tree:derives G(fact R(Succ q) Tree[p;tj d D(U i) T])):derives G(canonical q H K p i).
Proof.
 pose (md:=and_left _ _ _ tables). pose (tagger:=and_left _ _ _ (and_right _ _ _ tables)).
 pose (e:=SortOccurrence.from_tree _ _ _ _ p d D i T md tagger tree).
 apply and_intro;[exact(and_left _ _ _ e)|].
 eapply(Classifier.with_value _ _ _ _ _ (and_right _ _ _ e));intros J f m v grade.
 rewrite <-ArithmeticDomainSyntax.variables_substitution,Funded.universal_sub,!ArithmeticSubstitutionComposition.term_variables.
 pose proof(m _ tables)as mods;rewrite Allocation.models_ren in mods. pose (raw:=and_right _ _ _ (and_right _ _ _ mods)).
 eapply Funded.all_contexts;[exact(and_right _ _ _ raw)|].
 eapply ArithmeticScopeCarrier.lift_fact;[apply reflexive|exact(and_left _ _ _ mods)|exact(and_left _ _ _ raw)|exact grade].
Qed.
Definition packet q c d D t i:=ArithmeticBoundedQuantifierBlocks.exists_block 7(Allocation.store q)
 (And(Funded.named(up 7 q)(up 7 c)(up 7 d)(up 7 D)(up 7 t)(U(up 7 i)) Var)
 (canonical(up 7 q)(Var 1)(Var 3)(Var 5)(up 7 i))).
Lemma packet_ren q c d D t i f:rename_formula f(packet q c d D t i)=packet(rn f q)(rn f c)(rn f d)(rn f D)(rn f t)(rn f i).
Proof. unfold packet;rewrite ArithmeticBoundedClauseSyntax.block_rename,Allocation.store_ren;cbn [rename_formula].
 rewrite canonical_ren,<-ArithmeticDomainSyntax.variables_substitution,Funded.named_sub,!ArithmeticSubstitutionComposition.term_variables,ArithmeticArgumentPruning.unary_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Theorem enrich G q c d D t i (P:derives G(Funded.packet q c d D t(U i))):derives G(packet q c d D t i).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 7);[|exact P].
 match goal with |-derives (?A::?J) _=>pose (h:=here J A) end.
 apply and_intro;[exact h|].
 eapply at_sort;[exact(and_left _ _ _ h)|].
 pose(r:=and_left _ _ _ (and_right _ _ _ h)). exact(and_left _ _ _ (and_right _ _ _ r)).
Qed.
Print Assumptions at_sort.
Print Assumptions enrich.

From ManuscriptArithmeticElaboration Require FundedRoot.
Theorem scheduled G e c d D t i p l (md:ArithmeticSourceTreeInduction.certificate G e)
 (seg:derives G(PacketSchedule.frame e))(src:derives G(ArithmeticSourcePremiseInduction.source e c(tj d D t(U i))))
 (binary:derives G(SourceLengths.binary_row(e 0)(e 1)c p l))(height:derives G(Le(SourceLengths.index 814(e 6)l)(e 2))):
 derives G(packet(e 3)c d D t i).
Proof. apply enrich;exact(FundedRoot.assembled _ e c d D t(U i)p l md seg src binary height). Qed.
Print Assumptions scheduled.
