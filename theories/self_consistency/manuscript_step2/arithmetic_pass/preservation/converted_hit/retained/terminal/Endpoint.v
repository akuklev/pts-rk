(** The induction runs on the old physical typing key. Only the lambda
    case invokes the induction hypothesis, on its sixth stored field. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock
 ArithmeticEquality ArithmeticOrderDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptRetainedDomain Require Domain Construct.
From ManuscriptRetainedTerminal Require Nodes Packet.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition claim V H M c:=Imp(Le c M)(Nodes.outcome V H M c).
Definition body:=claim(Var 7)(Var 8)(Var 11)(Var 0).
Lemma at_row p x:ArithmeticFusedSymbolicVectorClock.value 7 body p x=claim(p 0)(p 1)(p 4)(x 0).
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,body,claim,Nodes.outcome;cbn [subst_formula];rewrite Domain.good_sub,Packet.result_sub;reflexivity. Qed.
Lemma small:bounded body.
Proof. apply bounded_imp;[apply bounded_le|apply bounded_or;[apply Domain.small|apply Packet.small]]. Qed.
Local Ltac good rule eq :=
 apply or_left;eapply Domain.transport;[apply under;exact eq|apply rule;eapply left_equality;[apply ArithmeticEquality.symmetry,under;exact eq|apply here]].
Lemma cases:TypingInduction.handles body (Eq Zero Zero).
Proof.
 intros G p a x op member six _ typed _ eqs recs raw ih.
 rewrite at_row;apply imp_intro;pose proof(eqs 3)as key.
 destruct op;cbn in member;try solve[exfalso;clear -member;intuition discriminate].
 - good Construct.sort key.
 - good Construct.variable key.
 - good Construct.product key.
 - pose proof(ih 0 _ eq_refl)as child;rewrite at_row in child.
   exact(Nodes.lambda _ (p 0)(p 1)(p 4)(x 0)(a 3)(a 4)(a 5)(a 6)(a 7)(a 8)
    (under _ _ _ key)(here _ _)(under _ _ _(Nodes.bound G p x typed 0 ltac:(lia)))(under _ _ _ child)).
 - apply or_right,under;exact(Nodes.halt G p x true _ typed key).
 - apply or_right,under;exact(Nodes.halt G p x false _ typed key).
Qed.
Theorem classify G V H R W M n D E c s T g
 (six:derives G(TypingProgram.model V R(Succ W)H))(old:derives G(typed V H n D E c s T g))
 (bound:derives G(Le c M)):derives G(Nodes.outcome V H M c).
Proof.
 pose(p:=fields [V;H;R;W;M](fun _=>Zero));pose(x:=fields [c;n;D;E;s;T;g](fun _=>Zero)).
 pose proof(TypingInduction.over_typing _ _ small cases G p x six (eq_reflexivity _ _) old)as both;
 rewrite at_row in both;exact(imp_elim _ _ _ both bound).
Qed.
Theorem from_row G V H R W n D E c s T g
 (six:derives G(TypingProgram.model V R(Succ W)H))(old:derives G(typed V H n D E c s T g))
 (outside:derives G(Not(Domain.good c c))):derives G(Packet.result V H c).
Proof.
 eapply or_elim;[exact(classify _ _ _ _ _ c _ _ _ _ _ _ _ six old (reflexive _ _))| |apply here].
 apply false_elim;eapply imp_elim;[apply under;exact outside|apply here].
Qed.
Print Assumptions classify.
Print Assumptions from_row.
