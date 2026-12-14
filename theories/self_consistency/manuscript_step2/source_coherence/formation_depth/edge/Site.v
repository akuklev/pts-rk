(** Original rule-13 locals and its three physical children. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationEdge Require Import ProductEdge.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticDigitBounds ArithmeticSourceTreeInduction ArithmeticModelCarrier
 ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticCallBounds
 ArithmeticNumeralDeductions ArithmeticTypedSourceApplicationRules ArithmeticHornInstanceSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Definition fields (z:env) m v p q base:=regs[z 0;z 1;z 2;z 3;z 4;z 5;z 6;z 9;z 10;z 11;z 12;m;v;p;q;base].
Definition inputs (z:env):=ProductEdge.guards(fields z Zero Zero Zero Zero Zero).
Definition goals13 (z:env):=[ej(z 0)(z 1)(z 4)(z 5)(U(z 9));
 ej(z 3)(binary GExtend(z 1)(z 4))(z 7)(z 8)(z 6);
 tj(z 3)(binary GExtend(z 1)(z 4))(z 6)(U(z 10))].
Lemma clause_head z:subst_term z(ArithmeticHornProofs.head ArithmeticCheckerRules.rule_lambda_equality)=
 invoke Rule[ProductEdge.key 13 [z 0;z 1;z 4;z 5;z 6;z 7;z 8;z 9;z 10];
  ej(z 0)(z 1)(binary TLam(z 4)(z 7))(binary TLam(z 5)(z 8))(pi(z 4)(z 6));codes(goals13 z)].
Proof. reflexivity. Qed.
Lemma from_guards G W R z (guard:derives G(ArithmeticClauseInvariant.values (ArithmeticHornInstanceSyntax.predicate R(Succ W))
 (map(subst_term z)(ArithmeticHornProofs.premises ArithmeticCheckerRules.rule_lambda_equality)))):
 facts G W R(inputs z).
Proof.
 cbn[ArithmeticCheckerRules.rule_lambda_equality make ArithmeticHornProofs.premises map ArithmeticClauseInvariant.values
  ArithmeticClauseInvariant.formulas]in guard.
 repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst in guard;repeat rewrite ArithmeticCallSyntax.invoke_subst in guard.
 Ltac pull x:=first[exact x|exact(and_left _ _ _ x)|let y:=constr:(and_right _ _ _ x)in pull y].
 unfold inputs,guards;cbn[facts];repeat split;first[pull guard|exact tt].
Qed.
Lemma moved_inputs G J W R z f (move:mv G J f)(gd:facts G W R(inputs z)):
 facts J(rn f W)(rn f R)(inputs(act f z)).
Proof.
 destruct gd as [d [cx [a [b [fam [na [nb [sn _]]]]]]]].
 Ltac moved mv0 h:=let r:=fresh in pose proof(mv0 _ h)as r;unfold ask in r;rewrite fact_rename in r;exact r.
 exact ltac:(repeat first[exact tt|split|moved move d|moved move cx|moved move a|moved move b|moved move fam|moved move na|moved move nb|moved move sn]).
Qed.
Lemma equals_add G n t:derives G(Eq(Add(numeral n)t)(Nat.iter n Succ t)).
Proof. induction n;[apply ArithmeticAdditionOrder.left_zero|].
 eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticEquality.successor,IHn].
Qed.
Lemma sponsor G j r cs:derives G(Le(Succ(Succ(Succ cs)))(pair_term j(pair_term r cs))).
Proof.
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
 unfold pair_term;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 eapply left_equality;[apply(equals_add G 3 cs)|].
 apply ArithmeticAdditionOrder.monotone;[apply ArithmeticNumeralDeductions.order;lia|].
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticPairDeductions.square_lower].
Qed.
Lemma copied G W R Q S qs (le:derives G(Le W Q))(old:derives G(model W R(Succ W)))
 (dst:derives G(model Q S(Succ Q)))(g:facts G W R qs):facts G Q S qs.
Proof. induction qs as [|[op xs] qs ih];[exact tt|]. split;[eapply ArithmeticModelCarrier.original_fact;[exact le|exact old|exact dst|exact(fst g)]|exact(ih(snd g))]. Qed.
Theorem small G W R z m v p q cs (gd:facts G W R(inputs z))
 (src:facts G W R(ProductEdge.proofs(fields z m v p q cs)))(fits:derives G(Le cs W))
 (mc:derives G(Le m(Workspace.price W)))(vc:derives G(Le v(Workspace.price W))):
 Workspace.small G(fields z m v p q cs)(Workspace.price W).
Proof.
 destruct gd as [d [cx [a [b [fam [na [nb [sn _]]]]]]]].
 destruct src as [dom [bod _]].
 intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]].
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 d)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 cx)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 d)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 sn)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 a)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 b)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 fam)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 na)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 nb)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 na)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 nb)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact mc.
 - exact vc.
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 dom)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 bod)(ArithmeticTermTowerBounds.increasing 256 G W)).
 - exact(transitive _ _ _ _ fits(ArithmeticTermTowerBounds.increasing 256 G W)).
 - destruct i;apply zero.
Qed.
Print Assumptions sponsor.
