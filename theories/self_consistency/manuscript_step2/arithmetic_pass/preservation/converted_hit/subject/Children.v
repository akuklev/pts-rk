(** Open the two child paths and inspect the actual erase_lam instruction.
    Its second physical recursive row gives the body wire under the binder. *)
From ManuscriptHitSubject Require Window Join.
From ManuscriptHitFamilies Require Rows.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require Import SignedRows.
From ManuscriptErasureSubstitute Require Import RawWrites AnswerViews.
From ManuscriptPassRounds Require RoundLogic.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn := rename_term.
Local Abbreviation ap := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation path V H n s t := (Rows.result V V H n s t).
Local Abbreviation signed := SignedRows.row.
Local Abbreviation dummy := TypingProgram.dummy.
Local Opaque ArithmeticTermTowerBounds.iterate.
Lemma inspected G z V H W R P K (world:Window.frame G z V H W R P K) n f u x l r v a b h ev ef eu
 (operator:derives G(erases V H n f l))(operand:derives G(erases V H n u r))
 (fn:derives G(erases V H n(lam a b)h))(arg:derives G(erases V H n v ev))
 (op_edge:derives G(signed V H n ef l h))(arg_edge:derives G(signed V H n eu r ev))
 (cut:derives G(sub W R Zero v b x)):
 derives G(path(Window.width z)(K 2)n(ap f u)x).
Proof.
 eapply(inspect_shape G V R(Succ W)H n elam (SignedRows.regs[Zero;a;b])h _ (Window.joint world)fn).
 intros J j k m N I O [C _];Join.target.
 pose(bound:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ I).
 pose(body:=transport_input _ _ _ _ _ _ _ _ (ArithmeticEquality.successor _ _ _ N)bound(C 1 _ _ eq_refl)).
 pose(same:=ArithmeticEquality.symmetry _ _ _ O).
 eapply(Join.from_body _ _ _ _ _ _ _ _ (Window.move _ _ _ _ _ _ _ _ _ _ m world)
  (rn j n)(rn j f)(rn j u)(rn j x)(rn j l)(rn j r)(rn j v)(rn j a)(rn j b)(rn j ev)(k 4)(rn j ef)(rn j eu)).
 - Join.carried m operator.
 - Join.carried m operand.
 - eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity|exact same|Join.carried m fn].
 - Join.carried m arg.
 - exact body.
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact same|Join.carried m op_edge].
 - Join.carried m arg_edge.
 - Join.carried m cut.
Qed.
Lemma operand G z V H W R P K (world:Window.frame G z V H W R P K) n f u x l v a b h ef
 (operator:derives G(erases V H n f l))(fn:derives G(erases V H n(lam a b)h))
 (op_edge:derives G(signed V H n ef l h))(child:derives G(path V H n u v))(cut:derives G(sub W R Zero v b x)):
 derives G(path(Window.width z)(K 2)n(ap f u)x).
Proof.
 eapply Rows.take;[exact child|];intros J j m r ev eu _ _ _ operand arg arg_edge;Join.target.
 eapply(inspected _ _ _ _ _ _ _ _ (Window.move _ _ _ _ _ _ _ _ _ _ m world)
  (rn j n)(rn j f)(rn j u)(rn j x)(rn j l)r(rn j v)(rn j a)(rn j b)(rn j h)ev(rn j ef)eu);
 first[exact operand|exact arg|exact arg_edge|Join.carried m operator|Join.carried m fn|
 Join.carried m op_edge|Join.carried m cut].
Qed.
Theorem from_children G z V H W R P K (world:Window.frame G z V H W R P K) n f u x v a b
 (operator:derives G(path V H n f(lam a b)))(arg:derives G(path V H n u v))
 (cut:derives G(sub W R Zero v b x)):derives G(path(Window.width z)(K 2)n(ap f u)x).
Proof.
 eapply Rows.take;[exact operator|];intros J j m l h ef _ _ _ op fn edge;Join.target.
 rewrite ArithmeticBinaryConstructors.binary_rename in fn.
 eapply(operand _ _ _ _ _ _ _ _ (Window.move _ _ _ _ _ _ _ _ _ _ m world)
  (rn j n)(rn j f)(rn j u)(rn j x)l(rn j v)(rn j a)(rn j b)h ef);
 first[exact op|exact fn|exact edge|Join.carried m arg|Join.carried m cut].
Qed.
Print Assumptions from_children.
