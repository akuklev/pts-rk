(** One degree pass, on the same two tags recovered from the supplied code
    of an arbitrary original typing derivation. No conversion proof or separate
    input scope certificate is supplied by the caller. *)
From ManuscriptArithmeticElaboration Require Export PassScopeInduction PassUse.
From ManuscriptArithmeticPass Require Import PassInduction TotalPass.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage TagPackets.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedBlockMapping ArithmeticScopeCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Definition packet p Q H a y c n:=ArithmeticBoundedQuantifierBlocks.exists_block 2 (Storage.ceiling Q)
 (And(PassScopePacket.fields(up 2 Q)(up 2 H)(up 2(seed p))(up 2(source p))(up 2 n)(up 2 c)(Var 1)(Var 0))
 (PassInduction.output (act(up 2)p)(up 2 a)(up 2 y)(up 2 n)(Var 1)(Var 0))).
Lemma layer_ren p i a y s f:rename_formula f(PassUse.layer p i a y s)=
 PassUse.layer(act(rn f)p)(rn f i)(rn f a)(rn f y)(rn f s).
Proof. unfold PassUse.layer,RawViews.old;cbn [rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,model_rename;reflexivity. Qed.
Theorem one_degree G p i a y Q R H c d D t A n
 (original:derives G(model Q R(Succ Q)))(tagger:derives G(SubjectTags.model(Storage.ceiling Q)H))
 (tree:derives G(fact R(Succ Q)Tree[c;tj d D t A]))(depth:derives G(fact R(Succ Q)Natural[d;n]))
 (bg:derives G(TotalPass.background p))
 (room:derives G(Le(ArithmeticScopeCarrier.scope_limit(Storage.ceiling Q))(seed p)))
 (ledger:derives G(PassUse.layer p i a y (Storage.ceiling Q))):derives G(packet p Q H a y c n).
Proof.
 assert (tables:derives G(PassScopeStep.resources Q H(seed p)(source p))).
 { apply and_intro;[exact tagger|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bg)))|exact room]]. }
 pose (scoped:=PassScopeInduction.from_tree _ _ _ _ _ _ _ _ _ _ _ _ original tables tree depth).
 eapply(ArithmeticBoundedBlockMapping.map_block 2);[|exact scoped].
 match goal with |-derives (?F::?J) _=>pose (h:=here J F);pose(m:=under_block 2 G (Storage.ceiling Q) F) end.
 apply and_intro;[exact h|].
 pose proof(m _ bg)as active;rewrite TotalPass.bg_ren in active.
 pose proof(m _ ledger)as paid;rewrite layer_ren,TagPackets.ceiling_ren in paid.
 pose (rest:=and_right _ _ _ (and_right _ _ _ paid)).
 pose (tag:=and_left _ _ _ (and_left _ _ _ h)).
 pose (fits:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 tag)).
 eapply PassUse.run;[exact active| |exact(and_right _ _ _ h)].
 apply and_intro;[exact(and_left _ _ _ paid)|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ paid))|]].
 apply and_intro;[exact(and_left _ _ _ rest)|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ rest))]].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact fits|exact(and_left _ _ _ (and_right _ _ _ rest))].
Qed.
Print Assumptions one_degree.

From ManuscriptArithmeticElaboration Require PassDepth.
Definition measured p Q R H a y c d:=BEx Q
 (And (fact(shift_term R)(Succ(shift_term Q))Natural[shift_term d;Var 0])
      (packet(act shift_term p)(shift_term Q)(shift_term H)(shift_term a)(shift_term y)(shift_term c)(Var 0))).
Theorem from_tree G p i a y Q R H c d D t A
 (original:derives G(model Q R(Succ Q)))(tagger:derives G(SubjectTags.model(Storage.ceiling Q)H))
 (tree:derives G(fact R(Succ Q)Tree[c;tj d D t A]))
 (bg:derives G(TotalPass.background p))
 (room:derives G(Le(ArithmeticScopeCarrier.scope_limit(Storage.ceiling Q))(seed p)))
 (ledger:derives G(PassUse.layer p i a y (Storage.ceiling Q))):derives G(measured p Q R H a y c d).
Proof.
 eapply(ArithmeticBoundedBlockMapping.map_block 1);[|exact(PassDepth.from_tree _ _ _ _ _ _ _ _ original tree)].
 match goal with |-derives (?F::?J) _=>pose(h:=here J F);pose(m:=under_block 1 G Q F) end.
 apply and_intro;[exact h|].
 pose proof(m _ original)as orig;rewrite model_rename in orig.
 pose proof(m _ tagger)as tags;rewrite TagInductionRules.model_ren in tags.
 pose proof(m _ tree)as src;rewrite fact_rename in src.
 pose proof(m _ bg)as bg1;rewrite TotalPass.bg_ren in bg1.
 pose proof(m _ room)as price;cbn [rename_formula] in price;rewrite ArithmeticScopeCarrier.scope_limit_rename,TagPackets.ceiling_ren in price.
 pose proof(m _ ledger)as funds;rewrite layer_ren,TagPackets.ceiling_ren in funds.
 eapply one_degree;[exact orig|exact tags|exact src|exact h|exact bg1|exact price|exact funds].
Qed.
Print Assumptions from_tree.
