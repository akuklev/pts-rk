(** Compare the output key allowance with the payload field of the actual
    scheduled deletion trace. All comparisons and row installations are EA
    deductions. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticTermTowerBounds ArithmeticExponentLaws ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Room.
From ManuscriptArithmeticTyping Require GradeInduction.
From ManuscriptCompactHit Require Children.
From ManuscriptReachSetup Require Standalone.
From ManuscriptPassCertificateCost Require Rewrite TraceBuild Composition Hit Double.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y := (derives G (Le x y)).
Definition middle v := Standalone.middle (Children.width v).
Definition payload mid := it 1088 mid.
Definition app (a : env) := Hit.whole (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) (a 7).
Definition allowance B c := Double.ceiling (Composition.weight B c).

(** These are the destination widths of Fired.from_joint when called on
    the two compact processed children at Children.width v. *)
Lemma heights v : (payload (middle v) = it 3168 v) /\ (Room.six (middle v) = it 3616 v).
Proof. split; reflexivity. Qed.

Lemma ticket_at_digit G v B c (base : le G B (Room.raw v)) (old : le G c (Room.raw v)) :
 le G (allowance B c) (Children.key_bound v).
Proof. exact (Composition.width G B c (Room.raw v) base old). Qed.
Lemma overrun G v mid (fund : le G (Children.width v) mid) :
 le G (Succ (Children.key_bound v)) (payload mid).
Proof.
 eapply transitive; [apply ArithmeticExponentLaws.lower|].
 eapply transitive; [exact (ArithmeticTermTowerBounds.height_monotone 1313 1824 ltac:(lia) G v)|].
 eapply transitive; [exact fund | apply (ArithmeticTermTowerBounds.increasing 1088)].
Qed.
(** No choice of the two heights in Nested.accepted can compare its
    output envelope with the next child allowance once it covers P. *)
Theorem nested_floor G v mid d h (fund : le G (Children.width v) mid)
 (covers : le G (payload mid) (Double.ceiling d)) :
 le G (Succ (Children.key_bound v)) (Double.ceiling (Double.score d h)).
Proof.
 eapply transitive; [exact (overrun G v mid fund)|].
 eapply transitive; [exact covers|apply Double.mono, Double.operand].
Qed.

(** At this very trace width, every y up to the declared payload is a
    permitted payload leaf at any two fixed input keys up to the payload. *)
Theorem leaf G mid H z x y (tab : derives G (Rewrite.table (Room.six mid) H))
 (operand : le G z (payload mid)) (body : le G x (payload mid)) (out : le G y (payload mid)) :
 derives G (Rewrite.row (Room.six mid) H (payload mid) z x y).
Proof.
 pose (P := payload mid).
 pose (regs := fields [P;z;x;y] (fun _=>Zero)).
 pose (inside := ArithmeticTermTowerBounds.height_monotone 1088 1536 ltac:(lia) G mid).
 apply (Rewrite.install G (Room.six mid) H Rewrite.payload regs tab).
 - intros [|[|[|[|i]]]] small; cbn [Rewrite.arity] in small; try lia;
   first [exact inside|exact (transitive _ _ _ _ operand inside)|exact (transitive _ _ _ _ body inside)|
          exact (transitive _ _ _ _ out inside)].
 - intros [|i] xs absent; discriminate.
 - exact out.
 - pose (reserve := ArithmeticTermTowerBounds.increasing 32 G P).
   eapply transitive; [apply (TraceBuild.address G P);
      first [exact reserve|exact (transitive _ _ _ _ operand reserve)|
             exact (transitive _ _ _ _ body reserve)|exact (transitive _ _ _ _ out reserve)]|].
   exact (ArithmeticTermTowerBounds.height_monotone 1344 1536 ltac:(lia) G mid).
Qed.

Definition test v mid B c H z x :=
 let P := payload mid in let V := Room.six mid in
 And (Rewrite.row V H P z x x) (And (Rewrite.row V H P z x P)
 (And (Le P V) (And (Le (Succ (Children.key_bound v)) P) (Not (Composition.ticket B c P))))).

Theorem same_inputs G v mid B c H z x
 (fund : le G (Children.width v) mid) (base : le G B (Room.raw v)) (old : le G c (Room.raw v))
 (tab : derives G (Rewrite.table (Room.six mid) H))
 (operand : le G z (Children.key_bound v)) (body : le G x (Children.key_bound v)) :
 derives G (test v mid B c H z x).
Proof.
 pose (strict := overrun _ _ _ fund).
 pose (cap := ArithmeticCallBounds.forget_successor _ _ _ strict).
 pose (z0 := transitive _ _ _ _ operand cap). pose (x0 := transitive _ _ _ _ body cap).
 apply and_intro; [exact (leaf _ _ _ _ _ _ tab z0 x0 x0)|].
 apply and_intro; [exact (leaf _ _ _ _ _ _ tab z0 x0 (reflexive _ _))|].
 apply and_intro; [exact (ArithmeticTermTowerBounds.height_monotone 1088 1536 ltac:(lia) G mid)|].
 apply and_intro; [exact strict|]. apply imp_intro.
 apply (imp_elim _ _ _ (ArithmeticDiscreteOrder.successor_impossible _ (Children.key_bound v))).
 eapply transitive; [apply under; exact strict|].
 eapply transitive; [apply here|apply under; exact (ticket_at_digit _ _ _ _ base old)].
Qed.

Theorem at_application G v mid B (a : env) H z x
 (fund : le G (Children.width v) mid) (base : le G B (Room.raw v)) (old : le G (app a) (Room.raw v))
 (tab : derives G (Rewrite.table (Room.six mid) H))
 (operand : le G z (Children.key_bound v)) (body : le G x (Children.key_bound v)) :
 derives G (test v mid B (app a) H z x).
Proof. exact (same_inputs _ _ _ _ _ _ _ _ fund base old tab operand body). Qed.

Definition digit B a := Add B (app a).
(** Open the bounded table constructed by EA at this root. Both trace
    rows use the two original physical application slots. *)
Theorem construct G B a Z
 (use : forall J f, ArithmeticSourceModelWitnesses.extends G J f -> forall H,
   let v := rename_term f (digit B a) in let mid := middle v in
   le J H (Room.table_bill (Room.six mid)) -> derives J (Rewrite.table (Room.six mid) H) ->
   derives J (test v mid (rename_term f B) (rename_term f (app a)) H
       (rename_term f (a 7)) (rename_term f (a 6))) -> derives J (rename_formula f Z)) :
 derives G Z.
Proof.
 pose (v := digit B a). pose (mid := middle v). pose (V := Room.six mid).
 pose (xs := [a 0;a 1;a 2;a 3;a 4;a 5;a 6;a 7]).
 pose (b0 := ArithmeticAdditionCancellation.extend_right G B (app a)).
 pose (c0 := ArithmeticDigitBounds.extend_left G B (app a)).
 pose (slot := fun i h => ArithmeticCallBounds.forget_successor _ _ _
   (GradeInduction.child_code G CApplication xs i h)).
 pose (old := transitive _ _ _ _ c0 (ArithmeticTermTowerBounds.increasing 1280 G v)).
 pose (base := transitive _ _ _ _ b0 (ArithmeticTermTowerBounds.increasing 1280 G v)).
 pose (both := transitive _ _ _ _ c0 (ArithmeticTermTowerBounds.increasing 1312 G v)).
 assert (inside : le G (Children.width v) mid) by apply (ArithmeticTermTowerBounds.increasing 256).
 eapply ex_elim; [exact (Rewrite.build G V)|].
 match goal with |-derives (?A :: ?L) _ => pose (m := ArithmeticSourceModelWitnesses.under_binder G A);
    pose (check := and_right _ _ _ (here L A)); pose (price := and_left _ _ _ (here L A)) end.
 apply (use _ S m (Var 0)); [exact price|exact check|].
 apply (same_inputs _ (shift_term v) (middle (shift_term v)) (shift_term B)
   (shift_term (app a)) (Var 0) (shift_term (a 7)) (shift_term (a 6))).
 - exact (m _ inside).
 - exact (m _ base).
 - exact (m _ old).
 - exact check.
 - exact (m _ (transitive _ _ _ _ (slot 7 ltac:(cbn;lia)) both)).
 - exact (m _ (transitive _ _ _ _ (slot 6 ltac:(cbn;lia)) both)).
Qed.
Print Assumptions nested_floor.
Print Assumptions at_application.
Print Assumptions construct.
