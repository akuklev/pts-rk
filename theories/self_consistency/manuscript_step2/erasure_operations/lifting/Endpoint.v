(** A bounded packet containing a reusable donor bank and the actual full
    and erased offsets at the requested count. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticTermTowerBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticEquality.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureLifting Require Export ModelBank Occurrence.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition layout i:=nth i[Var 7;Var 1;Var 2;Var 8;Var 3;Var 6;Var 0;Var 9;Var 4;Var 5;Var 10;Var 11;Var 12;Var 13]Zero.
Definition matrix:=And(basis layout)(Occurrence.pair layout(Var 14)).
Definition result z n k t y d:=RoundLogic.locals 6(ArithmeticTermTowerBounds.iterate 648 z)matrix
 [scopes z;offsets z;completion z;target z;n;k;t;y;d](fun _=>Zero).
Lemma pair_sub e d s:subst_formula s(Occurrence.pair e d)=Occurrence.pair(mapped(st s)e)(st s d).
Proof. unfold Occurrence.pair,BEx;cbn[subst_formula];rewrite off_sub,written_sub;unfold written,out,off,term_at,mapped,active;
 cbn[st lift_subst];rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma renamed z n k t y d f:rename_formula f(result z n k t y d)=result(rn f z)(rn f n)(rn f k)(rn f t)(rn f y)(rn f d).
Proof. unfold result;rewrite locals_ren;cbn[map];unfold scopes,offsets,completion,target;rewrite !ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Theorem at_budget G V H W R z n k t y d (v:derives G(Le V z))(w:derives G(Le W z))
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (kn:derives G(Le k n))(code:derives G(erases V H n t y))(lim:derives G(Le d(scopes z))):
 derives G(result z n k t y d).
Proof.
 eapply(with_basis G V H W R z n k t y _ v w raw old kn code);intros J f mv a bank B;rewrite renamed.
 eapply(RoundLogic.introduce _ _ _ _ _ _ a);[exact(table_codes _ _ _ bank)|].
 unfold RoundLogic.call,matrix;cbn[subst_formula];rewrite basis_sub,pair_sub;apply and_intro;[exact B|].
 apply(Occurrence.direct _ _ _ B);pose proof(mv _ lim)as D;cbn[rename_formula]in D;unfold scopes in D;
 rewrite ArithmeticTermTowerBounds.iterate_rename in D;exact D.
Qed.
Definition initial V W d:=Add(Add V W)d.
Theorem construct G V H W R n k t y d
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (kn:derives G(Le k n))(code:derives G(erases V H n t y)):
 derives G(result(initial V W d)n k t y d).
Proof.
 pose(h:=ArithmeticAdditionCancellation.extend_right G(Add V W)d).
 exact(at_budget _ _ _ _ _ _ _ _ _ _ _ (transitive _ _ _ _(ArithmeticAdditionCancellation.extend_right _ V W)h)
 (transitive _ _ _ _(ArithmeticDigitBounds.extend_left _ V W)h)raw old kn code
 (transitive _ _ _ _(ArithmeticDigitBounds.extend_left _ (Add V W)d)(ArithmeticTermTowerBounds.increasing 256 _ _))).
Qed.
Print Assumptions construct.
