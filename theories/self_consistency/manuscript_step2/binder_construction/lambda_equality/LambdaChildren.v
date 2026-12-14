(** Extract the seven premise trees used in the original rule-13 packet. *)
From BinderLambda Require Export LambdaClauses.
From BinderConstruction Require LambdaSite Induction.
From SignedPacket Require Packet Conversion SourceRule.
From SubstitutionBinders Require Import Ops.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation rr R Q := (fact R (Succ Q)).
Local Abbreviation U := (unary TSort).
Local Abbreviation ext := (binary GExtend).
Definition seen W T (z:nat->term) := formulas (map (Induction.actual W T)
 [tj(z 0)(z 1)(z 4)(U(z 9));tj(z 0)(z 1)(z 5)(U(z 9));ej(z 0)(z 1)(z 4)(z 5)(U(z 9));
 tj(z 3)(ext(z 1)(z 4))(z 6)(U(z 10));tj(z 3)(ext(z 1)(z 4))(z 7)(z 6);
 tj(z 3)(ext(z 1)(z 5))(z 6)(U(z 10));tj(z 3)(ext(z 1)(z 5))(z 8)(z 6)]).
Lemma seen_ren W T z f:rename_formula f(seen W T z)=seen (rn f W)(rn f T)(ProductRule.action f z).
Proof. unfold seen;cbn [map formulas rename_formula];rewrite !Induction.actual_ren;reflexivity. Qed.
Lemma open_actual G Q R j Z (h:derives G(Induction.actual Q R j))
 (use:forall J f c, extends G J f->derives J(rr (rn f R)(rn f Q) Tree[c;rn f j])->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ex_elim;[exact h|].
 match goal with |-derives (?H::?J) _=>exact(use _ S (Var 0)(under_binder G H)(and_right _ _ _ (here J H))) end.
Qed.

Lemma extracted G Q R W T z hd hb pd pb c
 (sm:derives G(model Q R(Succ Q))) (dest:derives G(model W T(Succ W)))
 (room:derives G(Le (ArithmeticTermTowerBounds.iterate LambdaSite.levels Q) W))
 (gd:derives G(ordinary Q R z))
 (domain:derives G(Packet.rows R Q (Conversion.claims (z 0)(z 1)(z 4)(z 5)(U(z 9))hd pd)))
 (body:derives G(Packet.rows R Q (Conversion.claims (z 3)(ext(z 1)(z 4))(z 7)(z 8)(z 6)hb pb)))
 (fam:derives G(rr R Q Tree[c;tj(z 3)(ext(z 1)(z 4))(z 6)(U(z 10))])):
 derives G(seen W T z).
Proof.
 pose proof (LambdaSite.from_packets G Q R W T z Q Q hd hb pd pb c sm dest room (LambdaClauses.literal _ _ _ _ gd)
 (reflexive _ _)(reflexive _ _)(save_rows _ _ _ _ sm domain)(save_rows _ _ _ _ sm body) fam) as changed.
 pose (inc:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing LambdaSite.levels G Q) room).
 pose (up:=fun xs h=>ArithmeticModelCarrier.original_fact _ _ _ _ _ Tree xs inc sm dest h).
 unfold seen;cbn [formulas map].
 do 5 (apply and_intro;[eapply Induction.enter;apply up;first[slot 1 domain|slot 2 domain|slot 0 domain|exact fam|slot 1 body]|]).
 apply and_intro;[slot 0 changed|apply and_intro;[slot 1 changed|apply eq_reflexivity]].
Qed.
Local Abbreviation dom Q R z := (signed Q R (z 0)(z 1)(z 4)(z 5)(U(z 9))).
Local Abbreviation bod Q R z := (signed Q R (z 3)(ext(z 1)(z 4))(z 7)(z 8)(z 6)).
Local Abbreviation family Q R z := (Induction.actual Q R (tj(z 3)(ext(z 1)(z 4))(z 6)(U(z 10)))).
Theorem harvest G Q R W T z (sm:derives G(model Q R(Succ Q))) (dest:derives G(model W T(Succ W)))
 (space:derives G(Le (ArithmeticTermTowerBounds.iterate LambdaSite.levels Q) W)) (gd:derives G(ordinary Q R z))
 (d:derives G(dom Q R z)) (b:derives G(bod Q R z)) (fam:derives G(family Q R z)):derives G(seen W T z).
Proof.
 eapply (open_signed _ _ _ _ _ _ _ _ _ d);intros J f mf hd pd dom0;rewrite seen_ren.
 pose proof (mf _ b) as b1;rewrite signed_ren in b1.
 eapply (open_signed _ _ _ _ _ _ _ _ _ b1);intros K g mg hb pb bod0;rewrite seen_ren.
 pose proof (mf _ fam) as f0;rewrite Induction.actual_ren in f0. pose proof (mg _ f0) as f1;rewrite Induction.actual_ren in f1.
 eapply (open_actual _ _ _ _ _ f1);intros L j c mj form;rewrite seen_ren.
 moved mf sm m0. moved mg m0 m1. moved mj m1 m.
 moved mf dest w0. moved mg w0 w1. moved mj w1 w.
 moved mf space p0. moved mg p0 p1. moved mj p1 space2.
 pose proof (mf _ gd) as g0;rewrite ordinary_ren in g0. pose proof (mg _ g0) as g1;rewrite ordinary_ren in g1.
 pose proof (mj _ g1) as guards;rewrite ordinary_ren in guards.
 pose proof (mg _ dom0) as d1;rewrite Packet.rows_ren,SourceRule.claims_ren in d1.
 pose proof (mj _ d1) as domain;rewrite Packet.rows_ren,SourceRule.claims_ren in domain.
 pose proof (mj _ bod0) as body;rewrite Packet.rows_ren,SourceRule.claims_ren in body.
 eapply extracted;[exact m|exact w|exact space2|exact guards|exact domain|exact body|exact form].
Qed.
Print Assumptions harvest.
