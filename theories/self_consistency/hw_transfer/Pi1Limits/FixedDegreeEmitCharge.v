From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution ArithmeticSerializationBounds ArithmeticTermTowerBounds ArithmeticCallSyntax
 ArithmeticBoundedWorkerLogarithm ArithmeticClauseFormula.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTerminal Require ObserverRows.
From Pi1Limits Require Export FixedDegreeEmitApply FixedDegreeEmitPort FixedDegreeEmitRead.
Local Abbreviation sum:=ObserverRows.sum.
Local Abbreviation fields:=RoundLogic.fields.
(** A fixed template with every variable grade code in a separate slot. *)
Definition charge (a:env) :=
 let keys:=[a 0;a 1;a 2;a 3;a 4;a 5;a 6;a 7] in
 let fc:=TypingProgram.ap(a 4)(a 5) in let mc:=TypingProgram.ap(a 8)(a 9) in
 sum [ProbeApplication.fee TypingProgram.elim_app
 ([Zero;HeadFacts.empty;HeadFacts.empty]++keys++[a 11;a 12;a 13;a 14]);
 invoke Scope[Zero;fc];invoke Scope[Zero;mc];sum(keys++[a 8;a 9]);
 invoke Tree[TypingProgram.node CApplication keys;mc];
 Workspace.price(sum[a 10;a 10;a 4;a 5;a 8;a 9;a 10]);
 ArithmeticSerializationBounds.limit fc;invoke Shift[Zero;fc;fc]].
Definition height:=ArithmeticTermTowerBounds.height(charge Var).
Lemma charge_paid a c G V d A B Y f m p x l q
 (bounds:forall j,derives G(Le(fields[nc a;nc c;A;B;f;x;p;q;m;l;d;numeral a;numeral c;numeral(Nat.max(S a)c);Y](fun _=>x)j)V)):
 derives G(Le(FixedDegreeEmitApply.bill a c d A B Y f m p x l q)(ArithmeticTermTowerBounds.iterate height V)).
Proof. exact(ArithmeticTermTowerBounds.expression_bound(charge Var) G
 (fields[nc a;nc c;A;B;f;x;p;q;m;l;d;numeral a;numeral c;numeral(Nat.max(S a)c);Y](fun _=>x)) V bounds). Qed.
(** All four digit fields are released at the same upper bound. *)
Definition inspect G S0 d N b Z (r:derives G(At.result S0 d N b))
 (use:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall K g,ArithmeticSourceModelWitnesses.extends J K g->
 forall T x m q, let e:=mapped(rename_term g)(mapped(rename_term f)(At.parameters S0 d N b)) in
 derives K(intact FixedDegreeEmitSyntax.edge T(e 1)(e 2)(e 0)x e) ->
 derives K(Le x(e 1))->derives K(Le m(e 1))->derives K(Le q(e 1))->
 derives K(FixedDegreeEmitNode.rows(bank e)(e 6)x m q(Aterm(dom S0))(numeral 3))->derives K(extra(bank e)x)->
 derives K(rename_formula g(rename_formula f Z))):derives G Z.
Proof.
 eapply(RoundChain.read_state _ _ _ _ _ _ r);intros J f M T x h.
 pose(P:=and_left _ _ _(and_right _ _ _ h)).
 pose proof(and_right _ _ _(and_right _ _ _ h))as live0;rewrite label_exact in live0.
 eapply(RoundLogic.eliminate _ _ _ _ _ _ _ live0);intros K g v a bounds body0.
 change (derives K(RoundLogic.call(body(dom S0))[a 0;a 1;rename_term g(rename_term f N);rename_term g x]
 (mapped(rename_term g)(mapped(rename_term f)(At.parameters S0 d N b)))))in body0.
 rewrite live_exact in body0.
 pose(R:=and_right _ _ _(and_right _ _ _(and_right _ _ _ body0))).
 eapply(use J f M K g v (rename_term g T)(rename_term g x)(a 0)(a 1));[
 |exact(v _ (and_left _ _ _ h))|exact(bounds 0 ltac:(lia))|exact(bounds 1 ltac:(lia))|exact(and_left _ _ _ R)|exact(and_right _ _ _ R)].
 pose proof(v _ P)as p;unfold intact in p;cbn [rename_formula] in p;
 rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,RoundPath.rows_ren in p;exact p.
Defined.
Print Assumptions inspect.
