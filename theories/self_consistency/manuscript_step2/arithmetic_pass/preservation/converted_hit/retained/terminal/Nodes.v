(** Branches refer only to the six typing certificate in the old table. *)
From Stdlib Require Import List Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedPathClosure
 ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticDiscreteOrder ArithmeticEquality ArithmeticPairDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptRetainedDomain Require Domain Construct.
From ManuscriptRetainedTerminal Require Path Packet.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition outcome V H M c:=Or(Domain.good M c)(Packet.result V H c).
Lemma bound G p x (typed:derives G(TypingInduction.judgment p x)) j (pos:j<7):derives G(Le(x j)(p 0)).
Proof. destruct j as [|[|[|[|[|[|[|j]]]]]]];try lia;apply ArithmeticDiscreteOrder.reflects;
 first[exact(field_bound _ _ _ _ _ 0 typed)|exact(field_bound _ _ _ _ _ 1 typed)|exact(field_bound _ _ _ _ _ 2 typed)|
 exact(field_bound _ _ _ _ _ 3 typed)|exact(field_bound _ _ _ _ _ 4 typed)|exact(field_bound _ _ _ _ _ 5 typed)|exact(field_bound _ _ _ _ _ 6 typed)]. Qed.
Definition tag (app:bool):=if app then CApplication else CConversion.
Lemma halt G p x app tail (typed:derives G(TypingInduction.judgment p x))
 (key:derives G(Eq(unary(tag app)tail)(x 0))):
 derives G(Packet.result(p 0)(p 1)(x 0)).
Proof.
 pose(v:=fun i=>if Nat.eqb i 7 then tail else x i).
 assert(fit:derives G(Le tail(p 0))).
 { eapply transitive;[|exact(bound G p x typed 0 ltac:(lia))].
   eapply right_equality;[exact key|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 apply(Packet.put _ _ _ _ v).
 - intros i hi;unfold v;destruct(Nat.eqb i 7)eqn:eq;[exact fit|apply bound;[exact typed|apply Nat.eqb_neq in eq;lia]].
 - apply and_intro;[exact typed|]. apply and_intro.
   + destruct app;[apply or_left|apply or_right];exact(ArithmeticEquality.symmetry _ _ _ key).
   + apply and_intro;[apply reflexive|apply ArithmeticFusedPathClosure.identity;exact(bound G p x typed 0 ltac:(lia))].
Qed.
Lemma lambda G V H M c ca cb A b B k (eq:derives G(Eq(node CAbstraction[ca;cb;A;b;B;k])c))
 (room:derives G(Le c M))(fit:derives G(Le c V))
 (ih:derives G(Imp(Le k M)(outcome V H M k))):derives G(outcome V H M c).
Proof.
 pose(lower:=right_equality _ _ _ _ eq(GradeInduction.child_code G CAbstraction [ca;cb;A;b;B;k] 5 ltac:(cbn;lia))).
 pose(answer:=imp_elim _ _ _ ih(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ lower)room)).
 eapply or_elim;[exact answer|apply or_left|apply or_right].
 - eapply Domain.transport;[apply under;exact eq|]. eapply Construct.lambda;[apply under;exact(left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eq)room)|apply here].
 - eapply Packet.prepend;[apply under;exact lower| |apply here].
   apply under;exact(Path.step G V (fields [Zero;ca;cb;A;b;B;k](fun _=>Zero)) c eq fit).
Qed.
Print Assumptions halt.
Print Assumptions lambda.
