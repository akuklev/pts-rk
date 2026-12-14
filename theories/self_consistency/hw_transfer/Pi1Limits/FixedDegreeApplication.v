(** Assemble the counterdiagram refuter applied to the fixed PTS witness.
    The input ports are positive rows for the two children. The parent
    typing, parent label and parent degree certificate are all written here. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticEquality.
From ManuscriptArithmeticTyping Require TypingProgram TypingRows HeadFacts.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticTerminal Require ObserverRows.
From ManuscriptProbeEntry Require ProbeApplication.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticPass Require RawViews Workspace.
From ManuscriptDegreeDescent Require DegreeCaps CapPrices.
From ManuscriptRoundPropagation Require Bank.
From ManuscriptPassRounds Require Import RoundLogic.
From Pi1Limits Require FixedDegreeBottom.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation regs := ProbeApplication.registers.
Local Abbreviation num := ArithmeticTreeCodes.numeral.
Local Abbreviation app := TypingProgram.ap.
Local Abbreviation empty := HeadFacts.empty.
Local Abbreviation bottom := ProbeApplication.bottom.
Local Abbreviation one := (Succ Zero).
Local Abbreviation sum := ObserverRows.sum.
Local Abbreviation L := and_left.
Local Abbreviation R := and_right.

Section Application.
Variables (d : nat) (b : env).
Variables (ca cb A B fn arg fn_key arg_key fn_marks arg_marks i g arg_head : term).

Definition key_fields := [ca;cb;A;B;fn;arg;fn_key;arg_key].
Definition key := TypingProgram.node CApplication key_fields.
Definition full := app fn arg.
Definition marks := app fn_marks arg_marks.
Definition typed_fields := [Zero;empty;empty] ++ key_fields ++ [i;one;g;bottom].
Definition label_fields := key_fields ++ [fn_marks;arg_marks].
Definition cap_fields := [num d;num d;fn;arg;fn_marks;arg_marks;arg_head].

(** All components of the room are fixed EA term constructors applied
    to the input registers. A producer may allocate larger receivers. *)
Definition bills := [ProbeApplication.fee TypingProgram.elim_app typed_fields;
 invoke Scope [Zero;full]; invoke Scope [Zero;marks]; sum label_fields;
 invoke Tree [key;marks]; Workspace.price (sum cap_fields)].
Definition bill := sum bills.
Definition output := fields (front 8 b ++ [key;full;marks]) (fun _ => Zero).

Definition function_rows :=
 CertificateLabels.paired (b 4)(b 5)(b 2)(b 3) Zero empty empty fn_key fn fn_marks
    (TypingProgram.prod ca cb A B) g.
Definition argument_rows :=
 CertificateLabels.paired (b 4)(b 5)(b 2)(b 3) Zero empty empty arg_key arg arg_marks A i.
Definition degree_rows := And (DegreeCaps.cap (b 6)(b 7) fn fn_marks (num d)(num d))
    (DegreeCaps.cap (b 6)(b 7) arg arg_marks arg_head (num d)).
Definition guards := And (fact (b 1)(Succ (b 0)) Natural [ca;i])
 (And (fact (b 1)(Succ (b 0)) Natural [cb;one])
 (And (fact (b 1)(Succ (b 0)) Maximum [Succ i;one;g])
      (fact (b 1)(Succ (b 0)) Substitute [Zero;arg;B;bottom]))).
Definition scoped t := RawViews.sc (b 0)(b 1) Zero t.

Theorem write G (models : derives G (Bank.models b))
 (space : forall j, In j [0;2;4;6] -> derives G (Le bill (b j)))
 (function : derives G function_rows) (argument : derives G argument_rows)
 (degrees : derives G degree_rows) (original : derives G guards)
 (sf : derives G (scoped fn)) (sa : derives G (scoped arg))
 (smf : derives G (scoped fn_marks)) (sma : derives G (scoped arg_marks)) :
 derives G (FixedDegreeBottom.intake d output).
Proof.
 pose (raw := L _ _ _ models). pose (six := L _ _ _ (R _ _ _ models)).
 pose (lab := L _ _ _ (R _ _ _ (R _ _ _ models))).
 pose (caps := R _ _ _ (R _ _ _ (R _ _ _ models))).
 assert (pay : forall n j, In j [0;2;4;6] -> derives G (Le (nth n bills Zero) (b j))).
 { intros n j member;exact (transitive _ _ _ _ (ObserverRows.at_sum bills n G) (space j member)). }
 change (derives G (And (Bank.models b) (And (scoped full) (And (scoped marks)
   (And (CertificateLabels.paired (b 4)(b 5)(b 2)(b 3) Zero empty empty key full marks bottom one)
        (DegreeCaps.cap (b 6)(b 7) full marks (num d)(num d))))))).
 apply and_intro;[exact models|apply and_intro;[|apply and_intro;[|apply and_intro]]].
 - exact (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode _ _ Zero fn arg raw sf sa
     (pay 1 0 ltac:(cbn;auto))).
 - exact (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode _ _ Zero fn_marks arg_marks raw smf sma
     (pay 2 0 ltac:(cbn;auto))).
 - apply and_intro.
   + eapply (ProbeApplication.install _ _ _ _ _ TypingProgram.elim_app typed_fields six (pay 0 2 ltac:(cbn;auto))).
     * exact (and_intro _ _ _ (L _ _ _ function) (and_intro _ _ _ (L _ _ _ argument) (eq_reflexivity _ _))).
     * exact (and_intro _ _ _ (L _ _ _ original) (and_intro _ _ _ (L _ _ _ (R _ _ _ original))
       (and_intro _ _ _ (L _ _ _ (R _ _ _ (R _ _ _ original)))
       (and_intro _ _ _ (R _ _ _ (R _ _ _ (R _ _ _ original))) (eq_reflexivity _ _))))).
     * apply eq_reflexivity.
   + apply (CertificateLabels.install G _ _ SubjectTags.application_case (regs label_fields) lab).
     * intros j _;exact (transitive _ _ _ _ (ObserverRows.at_sum label_fields j G) (pay 3 4 ltac:(cbn;auto))).
     * exact (and_intro _ _ _ (R _ _ _ function) (and_intro _ _ _ (R _ _ _ argument) (eq_reflexivity _ _))).
     * exact (pay 4 4 ltac:(cbn;auto)).
 - apply (CapPrices.funded G _ _ _ _ DegreeCaps.app_node (regs cap_fields) (sum cap_fields) caps).
   + intro j;apply ObserverRows.at_sum.
   + exact (pay 5 6 ltac:(cbn;auto)).
   + exact (L _ _ _ degrees,(R _ _ _ degrees,tt)).
   + exact tt.
   + apply eq_reflexivity.
Qed.
End Application.

Print Assumptions write.
