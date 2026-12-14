(** Starting at the original bottom query retains its actual binary digit
    length and tree in the same bounded matrix as the uncompressed cap. *)
From ManuscriptArithmeticElaboration Require Export SourceCapRoot.
From ManuscriptArithmeticDecoration Require SubjectTags TagPackets.
From ManuscriptDegreeDescent Require DegreeCaps.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticTypedSourceTreeViews
 ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition at_root Q R p c t l:=And(ArithmeticTypedSourceTreeViews.root_point Q R p c t l)
 (SourceCapRoot.packet Q R c(nc 0)).
Definition result Q R p:=ArithmeticBoundedQuantifierBlocks.exists_block 3 Q
 (at_root(up 3 Q)(up 3 R)(up 3 p)(Var 2)(Var 1)(Var 0)).
Theorem from_query G Q R p (raw:derives G(model Q R(Succ Q)))(query:derives G(fact R(Succ Q)BottomQuery[p])):
 derives G(result Q R p).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 3);[|exact(ArithmeticTypedSourceTreeViews.source G Q R p raw query)].
 match goal with |-derives (?F::?J) _=>pose (h:=here J F);pose(mv:=under_block 3 G Q F) end.
 apply and_intro;[exact h|]. pose proof(mv _ raw)as M;rewrite model_rename in M.
 exact(SourceCapRoot.from_original _ _ _ _ _ _ _ _ M (and_right _ _ _ h)).
Qed.
Definition inference Q R p:=Imp(And(model Q R(Succ Q))(fact R(Succ Q)BottomQuery[p]))(result Q R p).
Lemma matrix Q R p:bounded(inference Q R p).
Proof.
 unfold inference;apply bounded_imp.
 - apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|apply fact_bounded].
 - unfold result;apply ArithmeticBoundedQuantifierBlocks.exists_bounded.
   unfold at_root;apply bounded_and;[unfold ArithmeticTypedSourceTreeViews.root_point;apply bounded_and;apply fact_bounded|].
   unfold SourceCapRoot.packet;apply bounded_ex,bounded_and.
   + unfold SubjectTags.model,SubjectTags.table;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded.
   + unfold SourceCapRoot.original_table;apply bounded_ex,bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
     unfold SourceCapRoot.graph;apply bounded_ex,bounded_and;
     [unfold DegreeCaps.table;apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded|].
     unfold SourceCapRoot.depth;apply bounded_ex,bounded_and;[apply fact_bounded|].
     unfold SourceCapPacket.packet;apply ArithmeticBoundedQuantifierBlocks.exists_bounded.
     unfold SourceCapPacket.joined;apply bounded_and;[|apply fact_bounded].
     unfold PassScopePacket.fields;apply bounded_and.
     * unfold TagPackets.ready_formula;apply bounded_and;[apply fact_bounded|apply bounded_and;constructor].
     * unfold PassScopes.pair;apply bounded_and;apply fact_bounded.
Qed.
Definition sentence:=All(All(All(inference(Var 2)(Var 1)(Var 0)))).
Theorem closed:derives [] sentence.
Proof. do 3 apply all_intro;apply imp_intro.
 match goal with |-derives (?F::?J) _=>pose(h:=here J F) end.
 exact(from_query _ _ _ _ (and_left _ _ _ h)(and_right _ _ _ h)).
Qed.
Print Assumptions from_query.
Print Assumptions matrix.
Print Assumptions closed.
