(** The source callback returns only a bounded original term, scoped and
    tagged as the actual full shifted operand. All erased rows are derived. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticHornModelSubstitution ArithmeticSourceModelWitnesses ArithmeticDomainSyntax.
From ManuscriptSourceCoherence Require Untagged UntaggedView.
From ManuscriptUntaggedErasure Require Window.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Donor Frame RawWrites AnswerViews.
From ManuscriptSubstituteSourceDonor Require Import OriginalOperand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition fixed (e:nat->term):=And(frame e)(And(model(e 24)(e 25)(Succ(e 24)))(And(Untagged.table(e 26)(e 27))
 (And(Le(Window.base(e 24)(e 26))(e 6))(Le(Window.width(e 24)(e 26))(e 22))))).
Lemma fixed_sub e:subst_formula e(fixed Var)=fixed e.
Proof. unfold fixed;cbn[subst_formula];rewrite Frame.frame_sub,ArithmeticHornModelSubstitution.original_model_subst,
 Untagged.model_sub,Window.base_sub,Window.width_sub;reflexivity. Qed.
Lemma fixed_ren e f:rename_formula f(fixed e)=fixed(Frame.mapped(rn f)e).
Proof. rewrite <-(fixed_sub e),ArithmeticFormulaActions.rename_subst_formula,fixed_sub;reflexivity. Qed.
Lemma source_ren W R V H n u f:rename_formula f(source W R V H n u)=
 source(rn f W)(rn f R)(rn f V)(rn f H)(rn f n)(rn f u).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,source_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in field r].

Theorem from_rows G e n k u w u' (F:derives G(fixed e))
 (old:derives G(live history e n k u w))(link:derives G(shifted(e 3)(e 4)u u'))
 (row:derives G(source(e 24)(e 25)(e 26)(e 27)(Succ n)u')):
 derives G(next history e n k w u').
Proof.
 eapply ex_elim;[exact row|].
 match goal with |-derives (?A::?G0) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);
 pose proof(and_right _ _ _(here G0 A))as x end.
 unfold shift_formula;rewrite next_ren.
 pose proof(m _ F)as F1;rewrite fixed_ren in F1.
 pose proof(m _ old)as old1;rewrite live_ren in old1.
 pose proof(m _ link)as s;unfold shifted,original in s;rewrite fact_rename in s.
 pose(a:=Frame.mapped(rn S)e).
 eapply ex_elim;[exact(TypingProgram.build _ (a 12)(a 23)(Succ(a 22)))|].
 match goal with |-derives (?A::?J) _=>match type of F1 with derives ?I _=>pose(m1:=ArithmeticSourceModelWitnesses.under_binder I A)end;
 pose(z:=and_right _ _ _(here J A))end.
 unfold shift_formula;rewrite next_ren.
 pose proof(m1 _ F1)as F2;rewrite fixed_ren in F2.
 pose proof(m1 _ old1)as old2;rewrite live_ren in old2.
 match type of s with derives ?J _=>change(derives J (shifted(a 3)(a 4)(rn S u)(rn S u')))in s end.
 pose proof(m1 _ s)as s2;unfold shifted,original in s2;rewrite fact_rename in s2.
 match type of x with derives ?J _=>change(derives J (And(scoped(a 24)(a 25)(Succ(rn S n))(Var 0))(Untagged.row(a 26)(a 27)(Var 0)(rn S u'))))in x end.
 pose proof(m1 _ (and_left _ _ _ x))as sc;rewrite scope_ren in sc.
 pose proof(m1 _ (and_right _ _ _ x))as tag;rewrite UntaggedView.row_ren in tag.
 eapply(OriginalOperand.from_original _ (Frame.mapped(rn S)a) _ _ _ _ _ (Var 1)(Var 0));[field F2|field F2|field F2|exact z|field F2|field F2|exact old2|exact s2|exact sc|exact tag].
Qed.

Definition find_original P:=forall G e n k u w t a t' u',
 derives G(fixed e)->derives G(subst_formula e P)->derives G(Le k n)->
 derives G(erases(e 1)(e 2)(Succ n)t a)->derives G(sub(e 3)(e 4)k u t t')->
 derives G(live history e n k u w)->derives G(shifted(e 3)(e 4)u u')->
 derives G(source(e 24)(e 25)(e 26)(e 27)(Succ n)u').

Theorem provider P (find:find_original P):Donor.provider history(And(fixed Var)P).
Proof.
 intros G e n k u w t a t' u' facts cut parent row old shift.
 change(derives G(And(subst_formula e(fixed Var))(subst_formula e P)))in facts.
 pose proof(and_left _ _ _ facts)as F;rewrite fixed_sub in F.
 exact(from_rows G e n k u w u' F old shift(find G e n k u w t a t' u' F(and_right _ _ _ facts)cut parent row old shift)).
Qed.
Print Assumptions from_rows.
Print Assumptions provider.
