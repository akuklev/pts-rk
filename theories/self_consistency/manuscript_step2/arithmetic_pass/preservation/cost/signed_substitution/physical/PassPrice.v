(** Extract a depth and key budget from the actual two nested certificates.
    The old application, the processed operator and the signed field have
    different prices. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticPairDeductions ArithmeticTermTowerBounds ArithmeticExponentLaws
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFiniteSetActions.
From ManuscriptPassCertificateCost Require Slot Composition Physical Conversion Hit.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptRoundPropagation Require Room.
From ManuscriptSignedSubstitution Require Window.
From ManuscriptPhysicalSigned Require WalkRoom.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition local_base v:=it 1314 v.
Definition raw_out v:=it 1771 v. Definition six_out v:=it 2027 v.
Lemma node_field G tag xs i t(member:nth_error xs i=Some t):derives G(Le t(TypingProgram.node tag xs)).
Proof. eapply transitive;[exact(Physical.field_le G xs i t member)|]. eapply transitive;[apply Physical.mass_le|
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Theorem physical G v B i j C F f u p q proc A T child d n
 (old:derives G(Le(Hit.whole i j C F f u p q)v))(bill:derives G(Le B(Room.raw v)))
 (operator:derives G(Composition.ticket B p proc))(inside:derives G(Le(Conversion.cert A T child d)proc))
 (depth:derives G(Le n(Room.raw v))):
 derives G(Le(Add(Succ n)d)(local_base v)).
Proof.
 pose(old_p:=transitive _ _ _ _(node_field G CApplication[i;j;C;F;f;u;p;q]6 p eq_refl)old).
 pose(paid:=Slot.witness G v B p proc bill(transitive _ _ _ _ old_p(ArithmeticTermTowerBounds.increasing 1280 G v))operator).
 pose(key:=transitive _ _ _ _(node_field G CConversion[A;T;child;d]3 d eq_refl)(transitive _ _ _ _ inside paid)).
 apply(ArithmeticTermTowerBounds.sum_bound G _ _ (it 1312 v));[|exact key].
 eapply transitive;[exact(ArithmeticSuccessorDeductions.successor_monotone _ _ _ depth)|].
 eapply transitive;[exact(ArithmeticExponentLaws.lower G(Room.raw v))|exact(ArithmeticTermTowerBounds.height_monotone 1281 1312 ltac:(lia) G v)].
Qed.
Lemma slot_raw G v:derives G(Le(WalkRoom.raw_floor(local_base v))(raw_out v)).
Proof. exact(ArithmeticTermTowerBounds.height_monotone 1626 1771 ltac:(lia) G v). Qed.
Lemma slot_six G v:derives G(Le(WalkRoom.six_floor(local_base v))(six_out v)).
Proof. apply reflexive. Qed.
Lemma addresses G v w (h:derives G(Le w(six_out v))):derives G(Le(Room.table_bill w)(it 2033 v)).
Proof. pose proof(Window.expression G(Room.table_bill(Var 0))(fun _=>w)(six_out v)6(fun _=>h)ltac:(vm_compute;lia))as size.
 exact size. Qed.
Theorem slot G v:derives G(And(Le(WalkRoom.proof_floor(local_base v))(raw_out v))
 (And(Le(Room.table_bill(raw_out v))(it 2048 v))(Le(Room.table_bill(six_out v))(it 2048 v)))).
Proof. apply and_intro;[apply reflexive|apply and_intro];eapply transitive;[apply addresses|apply ArithmeticTermTowerBounds.height_monotone;lia|apply addresses|apply ArithmeticTermTowerBounds.height_monotone;lia];
 first[apply reflexive|apply ArithmeticTermTowerBounds.height_monotone;lia]. Qed.
(** A necessary condition of the unchanged Receiver.at_receiver API on
    the *identical* row. Its head address is already larger than every field. *)
Theorem strict G V H op xs i(row:derives G(fact H(Succ V)op xs)):derives G(Le(Succ(nth i xs Zero))V).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticCallBounds.field|].
 eapply transitive;[apply ArithmeticPairDeductions.right_bound|
 exact(ArithmeticDiscreteOrder.reflects _ _ _(and_left _ _ _ row))]. Qed.
Theorem no_small_source G v O H op xs i(old:derives G(Le O v))(large:derives G(Le v(nth i xs Zero))):
 derives G(Not(fact H(Succ O)op xs)).
Proof. apply imp_intro;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible _ v)|].
 exact(transitive _ _ _ _(ArithmeticSuccessorDeductions.successor_monotone _ _ _(under _ _ _ large))
  (transitive _ _ _ _(strict _ _ _ _ _ i(here _ _))(under _ _ _ old))).
Qed.
Print Assumptions physical.
Print Assumptions slot.
Print Assumptions no_small_source.
