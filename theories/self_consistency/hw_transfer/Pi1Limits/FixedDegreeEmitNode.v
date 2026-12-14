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
From Pi1Limits Require Export FixedDegreeEmitCut.
From PTSrk.SelfConsistency Require Import ArithmeticSerializationBounds ArithmeticSerializationSyntax
 ArithmeticSerializationStructural ArithmeticShiftConstructors ArithmeticArgumentPruning.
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

Section Successor.
Variables (b:env) (d A fn mf kf arg ma ka:term).
Definition key_fields := [nc 3;nc 3;A;A;fn;arg;kf;ka].
Definition key := TypingProgram.node CApplication key_fields.
Definition full := app fn arg.
Definition marks := app mf ma.
Definition typed_fields := [Zero;empty;empty] ++ key_fields ++ [num 3;num 3;num 4;A].
Definition label_fields := key_fields ++ [mf;ma].
Definition cap_fields := [d;d;fn;arg;mf;ma;d].
Definition bills := [ProbeApplication.fee TypingProgram.elim_app typed_fields;
 invoke Scope [Zero;full]; invoke Scope [Zero;marks]; sum label_fields;
 invoke Tree [key;marks]; Workspace.price (sum cap_fields);
 ArithmeticSerializationBounds.limit full;invoke Shift [Zero;full;full]].
Definition bill := sum bills.
End Successor.

Definition rows (b:env) d t m k A g :=
 And (RawViews.sc(b 0)(b 1)Zero t)
 (And (RawViews.sc(b 0)(b 1)Zero m)
 (And (CertificateLabels.paired(b 4)(b 5)(b 2)(b 3)Zero empty empty k t m A g)
      (DegreeCaps.cap(b 6)(b 7)t m d d))).
Definition extra (b:env) t := And (ArithmeticSerializationSyntax.certificate(b 0)(b 1)t)
 (rawrow Shift[Zero;t;t] b).
Local Abbreviation L0:=and_left. Local Abbreviation R0:=and_right.
Section Write.
Variables (G:list formula)(b:env)(d A fn mf kf arg ma ka:term).
Local Abbreviation q:= (key A fn kf arg ka).
Local Abbreviation new:= (full fn arg).
Local Abbreviation tag:= (marks mf ma).
Local Abbreviation ctx:= (TypingProgram.prod(nc 3)(nc 3)A A).
Local Abbreviation lines:= (bills d A fn mf kf arg ma ka).
Theorem write (models:derives G(Bank.models b))
 (space:widths G b (bill d A fn mf kf arg ma ka))
 (frow:derives G(rows b d fn mf kf ctx (num 4)))
 (arow:derives G(rows b d arg ma ka A (num 3)))
 (fx:derives G(extra b fn))(ax:derives G(extra b arg))
 (nat3:derives G(rawrow Natural[nc 3;num 3]b))
 (max43:derives G(rawrow Maximum[num 4;num 3;num 4]b))
 (cutA:derives G(rawrow Substitute[Zero;arg;A;A]b)):
 (derives G(rows b d new tag q A (num 3)) * derives G(extra b new))%type.
Proof.
 pose proof(rawmodel G b models)as raw.
 assert(pay:forall n j, In j [0;2;4;6] -> derives G(Le(nth n lines Zero)(b j))).
 { intros;eapply transitive;[apply ObserverRows.at_sum|apply space;assumption]. }
 pose(fpair:=L0 _ _ _(R0 _ _ _(R0 _ _ _ frow))).
 pose(apair:=L0 _ _ _(R0 _ _ _(R0 _ _ _ arow))).
 split.
 - apply and_intro;[|apply and_intro;[|apply and_intro]].
   + eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode);[exact raw|exact(L0 _ _ _ frow)|exact(L0 _ _ _ arow)|exact(pay 1 0 ltac:(cbn;auto))].
   + eapply (ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode);[exact raw|exact(L0 _ _ _(R0 _ _ _ frow))|exact(L0 _ _ _(R0 _ _ _ arow))|exact(pay 2 0 ltac:(cbn;auto))].
   + apply and_intro.
     * eapply(ProbeApplication.install _ _ _ _ _ TypingProgram.elim_app (typed_fields A fn kf arg ka) (sixmodel G b models)(pay 0 2 ltac:(cbn;auto))).
       -- exact(and_intro _ _ _(L0 _ _ _ fpair)(and_intro _ _ _(L0 _ _ _ apair)(eq_reflexivity _ _))).
       -- exact(and_intro _ _ _ nat3(and_intro _ _ _ nat3(and_intro _ _ _ max43(and_intro _ _ _ cutA(eq_reflexivity _ _))))).
       -- apply eq_reflexivity.
     * apply(CertificateLabels.install G _ _ SubjectTags.application_case (regs(label_fields A fn mf kf arg ma ka))(labmodel G b models)).
       -- intros j _;eapply transitive;[apply ObserverRows.at_sum|exact(pay 3 4 ltac:(cbn;auto))].
       -- exact(and_intro _ _ _(R0 _ _ _ fpair)(and_intro _ _ _(R0 _ _ _ apair)(eq_reflexivity _ _))).
       -- exact(pay 4 4 ltac:(cbn;auto)).
   + apply(CapPrices.funded G _ _ _ _ DegreeCaps.app_node (regs(cap_fields d fn mf arg ma))(sum(cap_fields d fn mf arg ma))(capmodel G b models)).
     * intro j;apply ObserverRows.at_sum.
     * exact(pay 5 6 ltac:(cbn;auto)).
     * exact(R0 _ _ _(R0 _ _ _(R0 _ _ _ frow)),(R0 _ _ _(R0 _ _ _(R0 _ _ _ arow)),tt)).
     * exact tt.
     * apply eq_reflexivity.
 - apply and_intro.
   + apply(ArithmeticSerializationStructural.binary_certificate G _ _ TApp fn arg raw (pay 6 0 ltac:(cbn;auto)) (L0 _ _ _ fx)(L0 _ _ _ ax)).
   + eapply(ArithmeticShiftConstructors.node G ArithmeticBinaryConstructors.AppNode);[exact raw|exact(R0 _ _ _ fx)|exact(R0 _ _ _ ax)|exact(pay 7 0 ltac:(cbn;auto))].
Defined.
End Write.
Print Assumptions write.
