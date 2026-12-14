(** Read a donor at the requested count directly from the original operand.
    A selected full offset endpoint is preserved literally. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticEquality ArithmeticFormulaActions ArithmeticDomainSyntax
 ArithmeticOffsetShiftProgram ArithmeticDigitSubstitution.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptErasureLifting Require Export Repeated.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Definition written(e:env)d u:=BEx(e 0)(And(off false(mapped sh e)(sh d)(Var 0))(out(mapped sh e)(sh d)(sh u)(Var 0))).
Lemma written_ren e d u f:rename_formula f(written e d u)=written(mapped(rn f)e)(rn f d)(rn f u).
Proof. unfold written,BEx;cbn[rename_formula];rewrite off_ren,out_ren;unfold off,out,term_at,mapped;cbn[rn lift_rename];
 rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G e d u v (r:derives G(off false e d v))(a:derives G(out e d u v)):derives G(written e d u).
Proof. apply(ex_intro _ _ v);unfold inst,written;cbn[subst_formula];rewrite off_sub;unfold out;rewrite paired_sub;
 cbn[subst_term replace_zero];unfold off,term_at,mapped;rewrite !ArithmeticEquality.instantiate_shift_term;
 exact(and_intro _ _ _ (field _ _ false _ _ r)(and_intro _ _ _ r a)). Qed.
Theorem at_full G e d u (B:derives G(basis e))(lim:derives G(Le d(e 5)))(full:derives G(off true e d u)):derives G(written e d u).
Proof.
 eapply(prior_offset _ _ false _ _ B lim);intros J f m v r;rewrite written_ren.
 pose proof(m _ full)as s;rewrite off_ren in s;pose proof(m _ B)as h;rewrite basis_ren in h.
 exact(put _ _ _ _ _ r(Repeated.commute _ _ _ _ _ h(m _ lim)s r)).
Qed.
Definition pair(e:env)d:=BEx(e 0)(And(off true(mapped sh e)(sh d)(Var 0))(written(mapped sh e)(sh d)(Var 0))).
Lemma pair_ren e d f:rename_formula f(pair e d)=pair(mapped(rn f)e)(rn f d).
Proof. unfold pair,BEx;cbn[rename_formula];rewrite off_ren,written_ren;unfold written,out,off,term_at,mapped,active;cbn[rn lift_rename];
 rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma written_sub e d u f:subst_formula f(written e d u)=written(mapped(subst_term f)e)(subst_term f d)(subst_term f u).
Proof. unfold written,BEx;cbn[subst_formula];rewrite off_sub;unfold out;rewrite paired_sub;unfold off,term_at,mapped;
 cbn[subst_term lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Theorem direct G e d (B:derives G(basis e))(lim:derives G(Le d(e 5))):derives G(pair e d).
Proof.
 eapply(prior_offset _ _ true _ _ B lim);intros J f m u r;rewrite pair_ren.
 apply(ex_intro _ _ u);unfold inst,pair;cbn[subst_formula];rewrite off_sub,written_sub;unfold mapped,off,term_at,written,out,active;
 cbn[subst_term replace_zero];unfold off,term_at,mapped;rewrite !ArithmeticEquality.instantiate_shift_term.
 pose proof(m _ B)as h;rewrite basis_ren in h.
 exact(and_intro _ _ _ (field _ _ true _ _ r)(and_intro _ _ _ r(at_full _ _ _ _ h(m _ lim)r))).
Qed.
Print Assumptions at_full.
Print Assumptions direct.
