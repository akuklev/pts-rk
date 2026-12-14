(** Carry the erased action of a physical full-term substitution into a
    paid raw model. Only the two erased input scopes determine its width. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticExistingRawSubstitution ArithmeticFactTransport
  ArithmeticRawSubstitutionModelSyntax ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptFixedSubstitute Require Endpoint.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews.
From ManuscriptUntaggedEquality Require CommonOutputs.
Import ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation six V H W R := (TypingProgram.model V R (Succ W) H).
Local Abbreviation row W R := (fact R (Succ W)).
Local Abbreviation sub := RawWrites.sub.

Lemma agree G S H C T V K X M W R n k u w b a t y j
  (original:derives G (raw C T)) (source:derives G (six S H C T))
  (final_raw:derives G (raw X M)) (final_six:derives G (six V K X M))
  (candidate_raw:derives G (raw W R)) (cut:derives G (Le k n))
  (operand:derives G (erases S H n u w)) (body:derives G (erases S H (Succ n) b a))
  (full:derives G (sub C T k u b t)) (out:derives G (erases V K n t y))
  (candidate:derives G (sub W R k w a j)) : derives G (Eq j y).
Proof.
  eapply (Endpoint.construct G (Add S C) S H C T n k u w b a t (Eq j y)
    (ArithmeticAdditionCancellation.extend_right _ _ _) (ArithmeticDigitBounds.extend_left _ _ _)
    original source cut operand body full).
  intros J f P L z mv auxiliary codes fit sub_z code_z.
  pose proof (mv _ final_raw) as fraw;pose proof (mv _ candidate_raw) as craw;rewrite model_rename in fraw,craw.
  pose proof (mv _ final_six) as fc;rewrite model_ren in fc.
  pose proof (mv _ out) as output;rewrite erases_ren in output.
  pose proof (mv _ candidate) as chosen;rewrite AnswerViews.sub_ren in chosen.
  eapply transitivity;[exact (CommonOutputs.substitution _ _ _ _ _ _ _ _ _ _ craw auxiliary chosen sub_z)|].
  exact (CommonOutputs.erasure _ _ _ _ _ _ _ _ _ _ _ _ _ _ auxiliary codes fraw fc code_z output).
Qed.

Theorem select G S H C T V K X M B P W R n k u w b a t y
  (original:derives G (raw C T)) (source:derives G (six S H C T))
  (final_raw:derives G (raw X M)) (final_six:derives G (six V K X M))
  (basis:derives G (raw B P)) (dest:derives G (raw W R))
  (room:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target B) W)) (cut:derives G (Le k n))
  (sc_arg:derives G (row B P Scope [n;w])) (sc_body:derives G (row B P Scope [Succ n;a]))
  (operand:derives G (erases S H n u w)) (body:derives G (erases S H (Succ n) b a))
  (full:derives G (sub C T k u b t)) (out:derives G (erases V K n t y)) :
  derives G (sub W R k w a y).
Proof.
  eapply ex_elim;[exact (ArithmeticExistingRawSubstitution.construct G B P W R n k w a basis dest room sc_arg sc_body cut)|].
  match goal with |- derives (?F::?I) _ =>
    pose (mv:=ArithmeticSourceModelWitnesses.under_binder G F);
    pose (candidate:=and_right _ _ _ (here I F)) end.
  unfold shift_formula; rewrite AnswerViews.sub_ren.
  pose proof (mv _ original) as srcR;pose proof (mv _ final_raw) as lastR;pose proof (mv _ dest) as dst;
    rewrite model_rename in srcR,lastR,dst.
  pose proof (mv _ source) as srcH;pose proof (mv _ final_six) as lastH;rewrite model_ren in srcH,lastH.
  pose proof (mv _ operand) as op;pose proof (mv _ body) as bd;pose proof (mv _ out) as res;rewrite erases_ren in op,bd,res.
  pose proof (mv _ full) as full';rewrite AnswerViews.sub_ren in full'.
  pose (eq:=agree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ srcR srcH lastR lastH dst (mv _ cut) op bd full' res candidate).
  eapply ArithmeticFactTransport.transport;[|exact candidate].
  exact (eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq,tt)))).
Qed.
Print Assumptions agree.
Print Assumptions select.

From PTSrk.SelfConsistency Require Import ArithmeticScopeModelRecovery ArithmeticSubstitutionModelRecovery
  ArithmeticOriginalModelExistence ArithmeticTermTowerBounds
  ArithmeticSuccessorDeductions ArithmeticCallBounds.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation size := ArithmeticSubstitutionModelRecovery.size.
Local Abbreviation basis_width := ArithmeticSubstitutionModelRecovery.syntax_limit.

Theorem from_fields G S H C T V K X M W R n k u w b a t y m
  (original:derives G (raw C T)) (source:derives G (six S H C T))
  (final_raw:derives G (raw X M)) (final_six:derives G (six V K X M))
  (dest:derives G (raw W R)) (room:derives G (Le (size m) W)) (cut:derives G (Le k n))
  (sc_arg:derives G (row W R Scope [n;w])) (sc_body:derives G (row W R Scope [Succ n;a]))
  (nm:derives G (Le n m)) (wm:derives G (Le w m)) (am:derives G (Le a m))
  (operand:derives G (erases S H n u w)) (body:derives G (erases S H (Succ n) b a))
  (full:derives G (sub C T k u b t)) (out:derives G (erases V K n t y)) :
  derives G (sub W R k w a y).
Proof.
  eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (basis_width m) (Succ (basis_width m)))|].
  match goal with |- derives (?F::?I) _ => pose (mv:=ArithmeticSourceModelWitnesses.under_binder G F);
    pose proof (and_right _ _ _ (here I F)) as basis end.
  unfold shift_term in basis;rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_rename in basis.
  pose proof (mv _ original) as srcR;pose proof (mv _ final_raw) as lastR;pose proof (mv _ dest) as dst;
    rewrite model_rename in srcR,lastR,dst.
  pose proof (mv _ source) as srcH;pose proof (mv _ final_six) as lastH;rewrite model_ren in srcH,lastH.
  pose proof (mv _ operand) as op;pose proof (mv _ body) as bd;pose proof (mv _ out) as res;rewrite erases_ren in op,bd,res.
  pose proof (mv _ full) as full';rewrite AnswerViews.sub_ren in full'.
  pose proof (mv _ sc_arg) as sw;pose proof (mv _ sc_body) as sa;rewrite fact_rename in sw,sa.
  pose proof (mv _ room) as fee;cbn [rename_formula] in fee;rewrite ArithmeticSubstitutionModelRecovery.size_rename in fee.
  unfold shift_formula;rewrite AnswerViews.sub_ren.
  eapply select;[exact srcR|exact srcH|exact lastR|exact lastH|exact basis|exact dst|exact fee|exact (mv _ cut)|
    | |exact op|exact bd|exact full'|exact res].
  - eapply ArithmeticScopeModelRecovery.from_fields;[exact dst|exact basis|apply reflexive|exact sw|
      apply successor_right;exact (mv _ nm)|apply successor_right;exact (mv _ wm)].
  - eapply ArithmeticScopeModelRecovery.from_fields;[exact dst|exact basis|apply reflexive|exact sa|
      apply ArithmeticSuccessorDeductions.successor_monotone;exact (mv _ nm)|apply successor_right;exact (mv _ am)].
Qed.
Print Assumptions from_fields.
