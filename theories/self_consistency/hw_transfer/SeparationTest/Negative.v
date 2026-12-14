(** Ground reflection at the literal shared translation. All inputs except
    the inclusive domain top, membership period and membership payload drop out. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From ModelData Require HierarchySeed.
From TableHierarchy Require Check Language.
From SeparationTest Require Source Ordinal.
Module Q := TableHierarchy.Check.
Module H := TableHierarchy.Language.
Definition wanted := H.conjH (Q.mem 83 81) (Q.same 83 80).
Definition column := H.conjH (Q.arr (Q.mem 83 82) wanted) (Q.arr wanted (Q.mem 83 82)).
Definition claim := H.sentence Source.claim.
Lemma literal : claim = Q.expand (Q.every 80 (Q.every 81
 (Q.no (Q.every 82 (Q.no (Q.every 83 column)))))).
Proof. reflexivity. Qed.

Local Abbreviation holds := Validation.holds.
Local Abbreviation entry := Validation.entry.
Local Lemma member_at v i j : holds v (Q.expand (Q.mem i j)) <->
 entry (v 1)(v 2)(v (20+i))(v (20+j)).
Proof. unfold Q.mem;cbn [Q.expand Q.field];apply Validation.row_iff;
 [discriminate|discriminate|intros;reflexivity|intros;reflexivity]. Qed.
Lemma column_at v : holds v(Q.expand column) <->
 Ordinal.equivalent (entry(v 1)(v 2)(v 103)(v 102))
 (Ordinal.meet (entry(v 1)(v 2)(v 103)(v 101)) (v 103=v 100)).
Proof.
 change (Ordinal.equivalent (holds v(Q.expand(Q.mem 83 82)))
         (Ordinal.meet (holds v(Q.expand(Q.mem 83 81))) (v 103=v 100)) <-> Ordinal.equivalent (entry(v 1)(v 2)(v 103)(v 102))
 (Ordinal.meet (entry(v 1)(v 2)(v 103)(v 101)) (v 103=v 100))).
 unfold Ordinal.equivalent,Ordinal.meet;rewrite !member_at;reflexivity.
Qed.
Local Lemma within_at v i p x (apart:i<>0) (fit:x<=v 0) :
 holds v (within i (V 0) p) -> holds(set v i x)p.
Proof. intro h;exact(proj1(Reflection.all_eval _ _ _ _ apart) h x fit). Qed.
Theorem fails v (room:2<=v 0)
 (inside:entry(v 1)(v 2)1 2)
 (down:forall y,y<=v 0->entry(v 1)(v 2)1 y->entry(v 1)(v 2)0 y) :
 ~holds v claim.
Proof.
 rewrite literal. set (A:=Q.expand column).
 set (test:=within 103 (V 0) A).
 set (pick:=Not(within 102 (V 0) (Not test))).
 change (~holds v(within 100 (V 0)(within 101 (V 0)pick))).
 intro h. pose proof(within_at v 100 _ 1 ltac:(discriminate) ltac:(lia) h) as first.
 pose proof(within_at (set v 100 1) 101 _ 2 ltac:(discriminate) room first) as ex.
 set (w:=set(set v 100 1)101 2) in *.
 change (~holds w(within 102(V 0)(Not test))) in ex.
 apply ex;apply Reflection.all_eval;[discriminate|]. intros y fy hcol.
 change (y<=v 0) in fy.
 pose proof(within_at (set w 102 y) 103 A 0 ltac:(discriminate) ltac:(apply Nat.le_0_l) hcol) as at0.
 pose proof(within_at (set w 102 y) 103 A 1 ltac:(discriminate) ltac:(change(1<=v 0);lia) hcol) as at1.
 apply column_at in at0,at1.
 exact (Ordinal.forbidden _ _ _ _ _ _ (down y fy) inside eq_refl (Nat.neq_0_succ 0) at0 at1).
Qed.
Theorem at_obstruction v (room:2<=v 0) (inside:entry(v 1)(v 2)1 2)
 (down:forall y,y<=v 0->entry(v 1)(v 2)1 y->entry(v 1)(v 2)0 y) :
 rejects v (H.sentence Source.claim).
Proof.
 exact(proj2(Reflection.ground _ (HierarchySeed.bounded_query _) v) (fails v room inside down)).
Qed.
Theorem at_rows v (room:2<=v 0)
 (rows:forall x y,x<=v 0->y<=v 0-> (entry(v 1)(v 2)x y <-> x<y)) :
 rejects v (H.sentence Source.claim).
Proof.
 apply at_obstruction;[exact room|apply rows;lia|].
 intros y fit hit;apply rows;try lia.
 assert (1<y) by (apply rows;[lia|exact fit|exact hit]);lia.
Qed.
Print Assumptions fails.
Print Assumptions at_rows.
