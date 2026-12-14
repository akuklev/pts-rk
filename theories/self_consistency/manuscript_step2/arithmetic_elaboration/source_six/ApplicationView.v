(** A selected original application exposes a selected direct typing
    application with the same full tag, labels and erasure. *)
From ManuscriptSourceSix Require Export ApplicationHead.
From ManuscriptArithmeticDecoration Require Import TagInduction TagInductionRules TagPackets SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation ap:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Lemma ready_from_row G W R H c d C t A x h (raw:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model(ceiling W)H))
 (tree:derives G(fact R(Succ W)Tree[c;tj d C t A]))(P:derives G(SubjectTags.row(ceiling W)H c x h)):
 derives G(ready_formula W H c x h).
Proof.
 eapply TagPackets.open_packet;[exact(TagInduction.typing _ _ _ _ _ _ _ _ _ raw tags tree)|].
 intros J z mv y k ready;rewrite TagPackets.formula_ren.
 pose proof(mv _ tags)as M;rewrite TagInductionRules.model_ren in M.
 pose proof(mv _ P)as L;unfold SubjectTags.row in L;rewrite fact_rename in L;cbn[map]in L.
 pose(chosen:=LeafOccurrence.formula_of _ _ _ _ _ _ ready).
 pose(E:=TaggerFunction.unique _ _ _ _ _ _ _ _ M(and_left _ _ _ chosen)L).
 pose(X:=LeafOccurrence.at_subject _ _ _ _ _ _ _ (and_left _ _ _ E)chosen).
 pose(cast:=eq_subst J k(rn z h)(ready_formula(sh(rn z W))(sh(rn z H))(sh(rn z c))(sh(rn z x))(Var 0))).
 unfold inst in cast;rewrite !TagPackets.formula_sub,!instantiate_shift_term in cast;exact(cast(and_right _ _ _ E)X).
Qed.
Theorem with_head G e Q R H d C f u T c X h y Z
 (F:=SignedRows.regs[Q;R;H;e 3;e 4;e 5;e 6;e 7;d;C])
 (raw:derives G(model Q R(Succ Q)))(tags:derives G(SubjectTags.model(ceiling Q)H))
 (selected:derives G(SignedFamily.selected F(ap f u)(occ T c X h y)))
 (use:forall J z,extends G J z->forall A B T' p q,
 derives J(fact(rn z R)(Succ(rn z Q))Children[codes[p;q];codes[tj(rn z d)(rn z C)(rn z f)(pi A B);tj(rn z d)(rn z C)(rn z u)A]])->
 derives J(SignedFamily.selected(SignedFamily.act(rn z)F)(ap(rn z f)(rn z u))
 (occ T'(ApplicationChildren.code(rn z d)(rn z C)(rn z f)(rn z u)A B T' p q)(rn z X)(rn z h)(rn z y)))->
 derives J(rename_formula z Z)):derives G Z.
Proof.
 pose(src:=and_left _ _ _ selected);pose(sel:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ selected))).
 pose(S:=ApplicationHead.from_tree _ _ _ _ _ _ _ _ _ _ _ _ raw tags src sel).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact S].
 match goal with |-derives (?A::?J)_=>pose(mv:=under_block 5 G Q A);pose(items:=here J A)end.
 pose proof(mv _ raw)as m;rewrite model_rename in m.
 pose proof(mv _ tags)as tg;rewrite TagInductionRules.model_ren in tg.
 pose proof(mv _ selected)as parent;rewrite SignedFamily.sel_ren in parent.
 pose(tree:=and_left _ _ _ (and_right _ _ _ items));pose(tag:=and_right _ _ _ (and_right _ _ _ items)).
 eapply(use _ _ mv (Var 0)(Var 1)(Var 2)(Var 3)(Var 4));[exact(and_left _ _ _ items)|].
 apply and_intro;[exact tree|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ parent))]].
 eapply ready_from_row;[exact m|exact tg|exact tree|exact tag].
Qed.
Print Assumptions ready_from_row.
Print Assumptions with_head.
