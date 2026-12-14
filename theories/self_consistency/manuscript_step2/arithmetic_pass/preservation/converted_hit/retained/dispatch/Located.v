(** Keep the terminal descent under the same eleven physical witnesses
    as the body, converted operand, and failed membership test. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptPricedDiagnostic Require Diagnostic Rows.
From ManuscriptRetainedDomain Require Domain.
From ManuscriptRetainedDispatch Require Site Residual.
From ManuscriptRetainedTerminal Require Packet.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition template:=And(Residual.template Site.test)(Packet.result(Var 11)(Var 1)(Var 8)).
Definition result U n D E F u marks j op:=locals 11(Diagnostic.room U)template[U;n;D;E;F;u;marks;j;op](fun _=>Zero).
Lemma small U n D E F u marks j op:bounded(result U n D E F u marks j op).
Proof. apply locals_bounded,bounded_and;[apply bounded_and;[apply ManuscriptPricedDiagnostic.Rows.small|apply bounded_imp;[apply ManuscriptRetainedDomain.Domain.small|constructor]]|apply Packet.small]. Qed.
Lemma result_ren U n D E F u marks j op f:rename_formula f(result U n D E F u marks j op)=
 result(rn f U)(rn f n)(rn f D)(rn f E)(rn f F)(rn f u)(rn f marks)(rn f j)(rn f op).
Proof. unfold result;rewrite locals_ren;reflexivity. Qed.
Lemma eval U n D E F u marks j op v:RoundLogic.call template(front 11 v++[U;n;D;E;F;u;marks;j;op])(fun _=>Zero)=
 And(And(ManuscriptPricedDiagnostic.Rows.rows(ManuscriptPricedDiagnostic.Rows.params U n D E F u marks j op)v)(Not(Site.test(v 8))))(Packet.result U(v 1)(v 8)).
Proof. unfold template,RoundLogic.call;cbn [subst_formula];rewrite Packet.result_sub.
 apply(f_equal2 And);[exact(Residual.eval Site.test Site.action [U;n;D;E;F;u;marks;j;op]v)|reflexivity]. Qed.
Lemma put G U n D E F u marks j op v (site:ManuscriptPricedDiagnostic.Rows.view G(ManuscriptPricedDiagnostic.Rows.params U n D E F u marks j op)v)
 (bad:derives G(Not(Site.test(v 8))))(terminal:derives G(Packet.result U(v 1)(v 8))):
 derives G(result U n D E F u marks j op).
Proof.
 apply(introduce G 11(Diagnostic.room U)template[U;n;D;E;F;u;marks;j;op](fun _=>Zero)v).
 - intros i hi;pose(b:=ArithmeticDigitBounds.extend_left G U(Supply.price U)).
   destruct i as [|[|[|i]]].
   + exact(transitive _ _ _ _ (ManuscriptPricedDiagnostic.Rows.raw_bound _ _ _ site)b).
   + exact(transitive _ _ _ _ (ManuscriptPricedDiagnostic.Rows.six_bound _ _ _ site)b).
   + exact(transitive _ _ _ _ (ManuscriptPricedDiagnostic.Rows.label_bound _ _ _ site)b).
   + exact(transitive _ _ _ _ (ManuscriptPricedDiagnostic.Rows.fits _ _ _ site(S(S(S i)))ltac:(lia)hi)(ArithmeticAdditionCancellation.extend_right G U(Supply.price U))).
 - rewrite eval;exact(and_intro _ _ _ (and_intro _ _ _ (ManuscriptPricedDiagnostic.Rows.pack _ _ _ site)bad)terminal).
Qed.
Theorem read G U n D E F u marks j op Z (packet:derives G(result U n D E F u marks j op))
 (use:forall J f,TypingViews.moves G J f->forall v,
 ManuscriptPricedDiagnostic.Rows.view J(ManuscriptPricedDiagnostic.Rows.params(rn f U)(rn f n)(rn f D)(rn f E)(rn f F)(rn f u)(rn f marks)(rn f j)(rn f op))v->
 derives J(Not(Site.test(v 8)))->derives J(Packet.result(rn f U)(v 1)(v 8))->derives J(rename_formula f Z)):derives G Z.
Proof. apply(eliminate G 11(Diagnostic.room U)template[U;n;D;E;F;u;marks;j;op](fun _=>Zero)Z packet).
 intros J f m v fits data;cbn [map]in data;rewrite eval in data.
 pose(l:=and_left _ _ _ data);exact(use _ _ m v(ManuscriptPricedDiagnostic.Rows.unpack _ _ _(and_left _ _ _ l))(and_right _ _ _ l)(and_right _ _ _ data)).
Qed.
Print Assumptions read.
