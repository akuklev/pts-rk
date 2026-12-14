(** A single bounded object formula for the numeral path and the two
    original certificates. All four models are the caller's models. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticTermTowerBounds ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticTypedVariable ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticSerializationSyntax.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTerminal Require ObserverRows.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptDegreeDescent Require DegreeCaps.
From Pi1Limits Require Export FixedDegreeEmitSeparation FixedDegreeEmitElementary.
Local Abbreviation row := FixedDegreeEmitNode.rows.
Local Abbreviation sub := subst_term.
Section Operator.
Context {F B} (p:FixedDegreeEmitPort.port F B).
Local Abbreviation nums := (numbers p).
Local Abbreviation grade0 := (FixedDegreeEmitPort.grade p).
Local Abbreviation degree0 := (FixedDegreeEmitUnary.degree p).
Definition facts (e:env) T x m q tag key :=
 And(intact FixedDegreeEmitSyntax.edge T (e 1)(e 2)(e 0)x e)
 (And(row(bank e)(e 6)x m q(Aterm(dom nums))(numeral 3))
 (row(bank e)(e 6)(TypingProgram.ap(SixCode.wire(op p))x)tag key
 (image(PassMachine.full(family p))0 x)(numeral grade0))).
Definition template := facts (tailvars 6)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5).
Definition bound (e:env) := ObserverRows.sum [RoundPath.tape_limit(e 1)(e 0);Succ(bank e 0);Succ(bank e 4)].
Definition packet (e:env) := RoundLogic.locals 6 (bound e) template [] e.
Lemma bound_ren e f:rename_term f(bound e)=bound(mapped(rename_term f)e).
Proof. reflexivity. Qed.
Lemma exact_fields e T x m q tag key:RoundLogic.call template [T;x;m;q;tag;key]e=facts e T x m q tag key.
Proof.
 unfold RoundLogic.call,template,facts,intact;cbn [subst_formula];
 rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst,RoundPath.rows_sub,!loc_sub,A_sub,
 !ArithmeticCallSyntax.numeral_subst,FixedDegreeEmitElementary.image_sub.
 unfold TypingProgram.ap,binary,SixCode.wire.
 rewrite ArithmeticTypedVariable.unary_subst,ArithmeticCallSyntax.pair_subst,lit_sub;reflexivity.
Qed.
Lemma small e : ElementaryArithmeticSyntax.bounded(packet e).
Proof. apply RoundLogic.locals_bounded;unfold template,facts,intact,row,RawViews.sc,CertificateLabels.paired,
 GradeInduction.typed,CertificateLabels.row,DegreeCaps.cap;
 repeat first [apply RoundPath.rows_small;constructor|apply ArithmeticBoundedDigits.digit_bounded|apply fact_bounded|apply bounded_and|constructor].
Qed.
Lemma put G e T x m q tag key (h:derives G(facts e T x m q tag key)):derives G(packet e).
Proof.
 pose proof(and_left _ _ _ h) as path.
 pose proof(and_left _ _ _(and_right _ _ _ h))as num.
 pose proof(and_right _ _ _(and_right _ _ _ h))as approw.
 pose(labelrow:=fun s mx k A g (r:derives G(row(bank e)(e 6)s mx k A g))=>
 and_right _ _ _(and_left _ _ _(and_right _ _ _(and_right _ _ _ r)))).
 pose(N:=labelrow _ _ _ _ _ num);pose(Y:=labelrow _ _ _ _ _ approw).
 assert(pay:forall i,derives G(Le(nth i [RoundPath.tape_limit(e 1)(e 0);Succ(bank e 0);Succ(bank e 4)]Zero)(bound e))) by
  (intro;apply ObserverRows.at_sum).
 eapply(RoundLogic.introduce _ _ _ _ _ _ (RoundLogic.fields[T;x;m;q;tag;key]Var)).
 - intros [|[|[|[|[|[|j]]]]]] inside;try lia.
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(and_left _ _ _ path)|exact(pay 0)].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(field_bound _ _ _ _ _ 1 (and_left _ _ _ num))|exact(pay 1)].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(field_bound _ _ _ _ _ 1 N)|exact(pay 2)].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(field_bound _ _ _ _ _ 0 N)|exact(pay 2)].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(field_bound _ _ _ _ _ 1 Y)|exact(pay 2)].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact(field_bound _ _ _ _ _ 0 Y)|exact(pay 2)].
 - change(derives G(RoundLogic.call template [T;x;m;q;tag;key]e));rewrite exact_fields;exact h.
Qed.
Theorem compile G N b (M:derives G(Bank.models b))(space:widths G b(FixedDegreeEmitUnary.room p N)):
 derives G(packet(At.parameters nums degree0 N b)).
Proof.
 apply(FixedDegreeEmitUnary.source p G N b _ M space);intros J f mf K g mg T x m q e path old result _.
 unfold packet;rewrite !RoundLogic.locals_ren,!bound_ren.
 apply(put K e T x m q (TypingProgram.ap(Quotation.labelled(operator_row p))m)(FixedDegreeEmitUnary.out p x q)).
 unfold facts.
 assert(d:e 6=numeral degree0).
 { change(rename_term g(rename_term f(numeral degree0))=numeral degree0).
   rewrite !ArithmeticCallSyntax.numeral_rename;reflexivity. }
 rewrite d;exact(and_intro _ _ _ path(and_intro _ _ _ old result)).
Qed.
Definition height := FixedDegreeEmitElementary.tower (FixedDegreeEmitUnary.room p).
Corollary at_exp G N b (M:derives G(Bank.models b))
 (space:widths G b(ArithmeticTermTowerBounds.iterate height N)):
 derives G(packet(At.parameters nums degree0 N b)).
Proof.
 apply compile;[exact M|intros j hj;eapply transitive;
 [exact(FixedDegreeEmitElementary.operator_bound _ _ p G N)|exact(space j hj)]].
Qed.
End Operator.
Definition separate rev := compile(FixedDegreeEmitSeparation.operator rev).
Definition separate_at_exp rev := at_exp(FixedDegreeEmitSeparation.operator rev).
Print Assumptions separate_at_exp.
Print Assumptions small.
Print Assumptions separate.
