(** Keep the failed test inside the binder of the exact paired body key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPricedDiagnostic Require Diagnostic Rows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Section Residual.
Variable test:term->formula.
Definition template:=And Diagnostic.template (Not(test(Var 8))).
Definition result U n D E F u marks j op:=locals 11(Diagnostic.room U)template[U;n;D;E;F;u;marks;j;op](fun _=>Zero).
Lemma small U n D E F u marks j op (s:bounded(test(Var 8))):bounded(result U n D E F u marks j op).
Proof. apply locals_bounded,bounded_and;[apply Rows.small|apply bounded_imp;[exact s|apply bounded_bot]]. Qed.
Lemma result_ren U n D E F u marks j op f:rename_formula f(result U n D E F u marks j op)=
 result(rn f U)(rn f n)(rn f D)(rn f E)(rn f F)(rn f u)(rn f marks)(rn f j)(rn f op).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Hypothesis action:forall x s,subst_formula s(test x)=test(subst_term s x).
Lemma eval xs v:RoundLogic.call template(front 11 v++xs)(fun _=>Zero)=
 And(Rows.rows(fields xs(fun _=>Zero))v)(Not(test(v 8))).
Proof.
 unfold template,RoundLogic.call;cbn [subst_formula Not].
 rewrite <-Diagnostic.evaluated;unfold RoundLogic.call;rewrite action;reflexivity.
Qed.
Theorem put G U n D E F u marks j op v
 (data:Rows.view G(Rows.params U n D E F u marks j op)v)(bad:derives G(Not(test(v 8)))):
 derives G(result U n D E F u marks j op).
Proof.
 apply(introduce G 11(Diagnostic.room U)template[U;n;D;E;F;u;marks;j;op](fun _=>Zero)v).
 - intros i hi;pose(b:=ArithmeticDigitBounds.extend_left G U(Supply.price U)).
   destruct i as [|[|[|i]]].
   + exact(transitive _ _ _ _ (Rows.raw_bound _ _ _ data)b).
   + exact(transitive _ _ _ _ (Rows.six_bound _ _ _ data)b).
   + exact(transitive _ _ _ _ (Rows.label_bound _ _ _ data)b).
   + exact(transitive _ _ _ _ (Rows.fits _ _ _ data(S(S(S i)))ltac:(lia)hi)(ArithmeticAdditionCancellation.extend_right G U(Supply.price U))).
 - rewrite eval;exact(and_intro _ _ _ (Rows.pack _ _ _ data)bad).
Qed.
Theorem read G U n D E F u marks j op Z (packet:derives G(result U n D E F u marks j op))
 (use:forall J f,TypingViews.moves G J f->forall v,
 Rows.view J(Rows.params(rn f U)(rn f n)(rn f D)(rn f E)(rn f F)(rn f u)(rn f marks)(rn f j)(rn f op))v->
 derives J(Not(test(v 8)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 apply(eliminate G 11(Diagnostic.room U)template[U;n;D;E;F;u;marks;j;op](fun _=>Zero)Z packet).
 intros J f m v fits data;rewrite eval in data.
 exact(use _ _ m v(Rows.unpack _ _ _(and_left _ _ _ data))(and_right _ _ _ data)).
Qed.
End Residual.
Print Assumptions put.
Print Assumptions read.
