(** A shifted original operand supplies its erasure, its erased scope and its
    size in the fixed seed. Zero-tag rows name the actual shifted full term. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSubstitutionComposition ArithmeticDigitSubstitution ArithmeticEquality ArithmeticSourceModelWitnesses.
From ManuscriptSourceCoherence Require Untagged UntaggedView.
From ManuscriptUntaggedErasure Require Erasure Window.
From AgreementIntegration Require AgreementRebase.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Donor Frame Geometry RawWrites SourceCandidate.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.

Definition source W R V H n u:=BEx W(And(scoped(sh W)(sh R)(sh n)(Var 0))
 (Untagged.row(sh V)(sh H)(Var 0)(sh u))).
Definition history:=source(Var 28)(Var 29)(Var 30)(Var 31)(Var 0)(Var 2).
Lemma bounded_history:bounded history.
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma source_sub W R V H n u f:subst_formula f(source W R V H n u)=
 source(subst_term f W)(subst_term f R)(subst_term f V)(subst_term f H)(subst_term f n)(subst_term f u).
Proof. unfold source,BEx,scoped,original,Untagged.row;cbn[subst_formula];rewrite !fact_subst;
 cbn[map subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma at_history e n k u w:provenance history e n k u w=source(e 24)(e 25)(e 26)(e 27)n u.
Proof. unfold provenance,RoundLogic.call,history;rewrite source_sub;reflexivity. Qed.
Lemma remember G e n k u w x(scope:derives G(scoped(e 24)(e 25)n x))(tag:derives G(Untagged.row(e 26)(e 27)x u)):
 derives G(provenance history e n k u w).
Proof.
 rewrite at_history;apply(ex_intro _ _ x);unfold inst,source,BEx,scoped,original,Untagged.row;cbn[subst_formula];rewrite !fact_subst;
 cbn[map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 exact(and_intro _ _ _(within _ _ _ _ _ 1 scope)(and_intro _ _ _ scope tag)).
Qed.

Theorem from_original G e n k u w u' x' S
 (F:derives G(frame e))(raw:derives G(model(e 24)(e 25)(Succ(e 24))))(tags:derives G(Untagged.table(e 26)(e 27)))
 (seed_six:derives G(TypingProgram.model(e 12)(e 23)(Succ(e 22))S))
 (base:derives G(Le(Window.base(e 24)(e 26))(e 6)))(room:derives G(Le(Window.width(e 24)(e 26))(e 22)))
 (old:derives G(live history e n k u w))(full:derives G(shifted(e 3)(e 4)u u'))
 (scope:derives G(scoped(e 24)(e 25)(Succ n)x'))(tag:derives G(Untagged.row(e 26)(e 27)x' u')):
 derives G(next history e n k w u').
Proof.
 pose(ready:=Erasure.from_rows G(e 24)(e 25)(e 26)(e 27)(e 22)(e 23)(e 12)S(Succ n)x' u'
  raw tags(get _ _ seed_raw F)seed_six room(transitive _ _ _ _ room(grow G e 1 7 ltac:(lia)F))scope tag).
 eapply(Window.open_result _ _ _ _ _ _ ready);intros J f mv y received;rewrite next_ren.
 pose(a:=Frame.mapped(rn f)e);pose proof(mv _ F)as fees;rewrite frame_ren in fees.
 pose proof(mv _ seed_six)as sm;rewrite model_ren in sm.
 pose proof(mv _ scope)as sc;unfold scoped,original in sc;rewrite fact_rename in sc.
 pose proof(mv _ tag)as t;rewrite UntaggedView.row_ren in t.
 pose proof(mv _ base)as size;cbn[rename_formula]in size.
 rewrite <-(ArithmeticSubstitutionComposition.term_variables (Window.base(e 24)(e 26)) f),Window.base_sub,!ArithmeticSubstitutionComposition.term_variables in size.
 pose(raw_size:=within _ _ _ _ _ 1 sc).
 pose(small:=transitive _ _ _ _ (Window.paid_bound J (a 24)(a 26)(rn f x')y raw_size(and_right _ _ _(and_right _ _ _ received)))size).
 pose(c:=AgreementRebase.store _ _ _ _ _ _ _ _ _ _ _ (get _ _ seed_raw fees)(get _ _ target_raw fees)
   (grow J a 1 6 ltac:(lia)fees)sm(get _ _ target_six fees)(reflexive _ _)(and_left _ _ _ received)).
 pose proof(mv _ old)as prev;rewrite live_ren in prev.
 pose proof(mv _ full)as s;unfold shifted,original in s;rewrite fact_rename in s.
 apply(SourceCandidate.from_codes _ _ a _ _ _ _ _ y fees prev s).
 exact(and_intro _ _ _ small(and_intro _ _ _(and_left _ _ _(and_right _ _ _ received))
  (and_intro _ _ _ c(remember J a _ _ _ y(rn f x')sc t)))).
Qed.
Print Assumptions from_original.
