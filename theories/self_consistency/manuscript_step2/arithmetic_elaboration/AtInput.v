(** Keep the pass-layer request on the observed full wire. A separately
    chosen ledger therefore only needs enough stages for this actual input. *)
From ManuscriptArithmeticElaboration Require Export SourcePass.
From ManuscriptArithmeticPass Require Import PassInduction TotalPass.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticScopeCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Definition result p i a y Q H c n :=
 ArithmeticBoundedQuantifierBlocks.exists_block 2 (Storage.ceiling Q)
 (And (PassScopePacket.fields(up 2 Q)(up 2 H)(up 2(seed p))(up 2(source p))(up 2 n)(up 2 c)(Var 1)(Var 0))
 (Imp (PassUse.layer(act(up 2)p)(up 2 i)(up 2 a)(up 2 y)(Var 1))
      (PassInduction.output(act(up 2)p)(up 2 a)(up 2 y)(up 2 n)(Var 1)(Var 0)))).
Theorem from_tree G p i a y Q R H c d D t A n
 (original:derives G(model Q R(Succ Q)))(tagger:derives G(SubjectTags.model(Storage.ceiling Q)H))
 (src:derives G(fact R(Succ Q)Tree[c;tj d D t A]))(num:derives G(fact R(Succ Q)Natural[d;n]))
 (bg:derives G(TotalPass.background p))
 (room:derives G(Le(ArithmeticScopeCarrier.scope_limit(Storage.ceiling Q))(seed p))):
 derives G(result p i a y Q H c n).
Proof.
 assert (tables:derives G(PassScopeStep.resources Q H(seed p)(source p))).
 { apply and_intro;[exact tagger|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bg)))|exact room]]. }
 eapply(ArithmeticBoundedBlockMapping.map_block 2);
 [|exact(PassScopeInduction.from_tree _ _ _ _ _ _ _ _ _ _ _ _ original tables src num)].
 match goal with |-derives (?F::?J) _=>pose(h:=here J F);pose(m:=under_block 2 G (Storage.ceiling Q) F) end.
 apply and_intro;[exact h|apply imp_intro]. pose proof(m _ bg)as active;rewrite TotalPass.bg_ren in active.
 eapply PassUse.run;[apply under;exact active|apply here|apply under;exact(and_right _ _ _ h)].
Qed.
Print Assumptions from_tree.
