(** Open the physical conversion on the body while preserving its marks,
    depth, two extended contexts, and grade. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction.
From ManuscriptPassLabels Require LabelViews CertificateLabels.
From ManuscriptPricedReturn Require Shell.
From ManuscriptPricedOneConversion Require Conversion.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptPricedDeletion Require Ledger.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation le G x y := (derives G(Le x y)).

Definition inner (a:env) key classifier i := match i with 5=>key|8=>classifier|_=>a i end.
Definition shape (a:env) A k ep := Eq(a 5)(Shell.key A(a 8)k ep).
Lemma price G a A k ep h (s:derives G(shape a A k ep))(bill:le G(a 5)h):
 le G(Shell.key A(a 8)k ep)h.
Proof. exact(left_equality _ _ _ _ s bill). Qed.
Lemma sizes G a A k ep d h (s:derives G(shape a A k ep))(paid:Ledger.inputs G a d h):
 Ledger.inputs G(inner a k A)d h.
Proof.
 destruct paid as [q u m c b l t].
 pose(total:=price _ _ _ _ _ _ s c).
 pose(field:=fun j (ok:j<4)=>transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
   (GradeInduction.child_code G CConversion[A;a 8;k;ep]j ok))total).
 constructor;first[exact q|exact u|exact m|exact b|exact l|exact(field 2 ltac:(lia))|exact(field 0 ltac:(lia))].
Qed.

Definition literal (a:env) A k ep := inner a (Shell.key A(a 8)k ep)(a 8).
Lemma physical G V H L K a A k ep (s:derives G(shape a A k ep))
 (parent:derives G(Computation.old_body V H L K a)):
 derives G(Computation.old_body V H L K(literal a A k ep)).
Proof.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ parent)].
   repeat split;first[exact s|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ parent)].
   repeat split;first[exact s|apply eq_reflexivity|exact tt].
Qed.

Lemma child G W R V H L K a A k ep (old:Models.models G W R V H L K)
 (parent:derives G(Computation.old_body V H L K(literal a A k ep))):
 derives G(Computation.old_body V H L K(inner a k A)).
Proof.
 apply and_intro.
 - eapply(Conversion.view G V W R H (Succ(a 0))(TypingProgram.extend(a 1)(a 3))(TypingProgram.extend(a 2)(a 4))
  k(a 6)A(a 8)(a 9)ep _ (Models.six old)(and_left _ _ _ parent)).
  intros J f mv x y data;unfold GradeInduction.typed;rewrite fact_rename;exact(and_left _ _ _ data).
 - exact(LabelViews.conversion _ _ _ _ _ _ _ _(Models.labels old)(and_right _ _ _ parent)).
Qed.
Print Assumptions child.
