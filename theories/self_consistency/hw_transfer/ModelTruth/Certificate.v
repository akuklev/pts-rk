(** One bounded R certificate per prescribed standard Hw axiom prefix.
    Compilation emits only symbolic Gallina definitions in the source files. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Syntax.
From Fragments Require CodedFragments.
From Uniform Require Import Language GroundLogic Certificates.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From ModelTruth Require Assignment Table Read Fixed Gates.
Import ListNotations.
Module H := Hw.Syntax.
Module Data := ModelData.Table.

Definition listing i := within 7 (V 1)
 (Gates.eqv (row (V 3) (V 4) (N i) (V 7))
 (match CodedFragments.axiom_at i with Some p=>Eq (V 7) (N (Table.id p))|None=>Bot end)).
Lemma listing_ok k i (small:i<=k) : Validation.holds (Gates.bank k) (listing i).
Proof.
 apply (proj2 (Reflection.all_eval _ 7 1 _ ltac:(discriminate)));intros j bound.
 pose (v:=set (Gates.bank k) 7 j).
 assert (equiv : Validation.holds v (row (V 3) (V 4) (N i) (V 7)) <-> Table.accepted i j=true).
 { rewrite Validation.row_iff;try discriminate;try solve [intros;reflexivity].
   apply Data.read; change (j<=Table.window k) in bound;pose proof (Table.ceiling (Table.window k));unfold Table.window in *;lia. }
 set (body:=match CodedFragments.axiom_at i with Some p=>Eq (V 7)(N(Table.id p))|None=>Bot end).
 set (tag:=row (V 3)(V 4)(N i)(V 7)) in *.
 change ((Validation.holds v tag -> Validation.holds v body) /\ (Validation.holds v body -> Validation.holds v tag)).
 unfold body.
 rewrite equiv;unfold Table.accepted. destruct (CodedFragments.axiom_at i); cbn [Validation.holds value].
 - rewrite Nat.eqb_eq;change (v 7) with j;intuition congruence.
 - intuition discriminate.
Qed.
Definition listing_bounded i : Reflection.bounded (listing i).
Proof.
 unfold listing,Gates.eqv,row;destruct(CodedFragments.axiom_at i);
 repeat first [apply Reflection.b_all|apply Reflection.b_both|apply Reflection.b_arr|
   apply Reflection.b_ex|apply Reflection.b_eq|apply Reflection.b_bot|discriminate].
Defined.

Fixpoint many (xs:list nat) (body:nat->stmt) : stmt :=
 match xs with []=>Gates.yes|x::ys=>Both (body x) (many ys body) end.
Lemma many_ok v xs body (all:forall i,In i xs->Validation.holds v (body i)) :
 Validation.holds v (many xs body).
Proof. induction xs;[reflexivity|]. split;[apply all;now left|apply IHxs;intros;apply all;now right]. Qed.
Definition many_bounded xs body (small:forall i,Reflection.bounded(body i)) : Reflection.bounded(many xs body).
Proof. induction xs;[apply Reflection.b_eq|apply Reflection.b_both;auto]. Defined.

Fixpoint visit k d p : stmt :=
 let cells:=many (seq 0 (Data.size k^d)) (fun e=>Gates.check k e p) in
 match p with
 | H.Imp a b=>Both cells (Both (visit k d a) (visit k d b))
 | H.Not a=>Both cells (visit k d a)
 | H.All a=>Both cells (visit k (S d) a)
 | _=> cells end.
Lemma visit_ok k p : forall d, Table.room k d p <= Table.window k -> Validation.holds (Gates.bank k) (visit k d p).
Proof.
 induction p as [t u|r t|r t u|r t u w|p ih q jh|p ih|p ih];intros d space;
 cbn [visit];try split;try split;
 first [apply many_ok;intros e included;apply in_seq in included;
        apply Gates.check_ok with d;[exact space|lia]|
        apply ih;cbn [Table.room] in space;lia|apply jh;cbn [Table.room] in space;lia].
Qed.
Definition visit_bounded k p : forall d, Reflection.bounded(visit k d p).
Proof. induction p; intro d; cbn [visit]; repeat first [apply many_bounded;intro;apply Gates.check_bounded|
 apply Reflection.b_both|apply IHp1|apply IHp2|apply IHp]. Defined.

Definition line k i := Both (listing i) (match CodedFragments.axiom_at i with
 | Some p=>visit k (Assignment.slots p) p | None=>Gates.yes end).
Definition program k := Both Fixed.test (many (seq 0 (S k)) (line k)).
Definition bounded k : Reflection.bounded (program k).
Proof.
 apply Reflection.b_both;[apply Fixed.bounded|]. apply many_bounded; intro i.
 apply Reflection.b_both;[apply listing_bounded|]. destruct (CodedFragments.axiom_at i);
 [apply visit_bounded|apply Reflection.b_eq].
Defined.
Theorem valid k : Validation.holds (Gates.bank k) (program k).
Proof.
 split; [exact (Fixed.real k)|]. apply many_ok; intros i incl; apply in_seq in incl.
 split;[apply listing_ok;lia|]. pose proof (Table.available k i ltac:(lia)) as fits.
 unfold Table.required in fits; destruct(CodedFragments.axiom_at i);[apply visit_ok; exact fits|reflexivity].
Qed.
Theorem ground k : proves (Gates.bank k) (program k).
Proof. exact (proj1 (Reflection.ground _ (bounded k) _) (valid k)). Qed.
Print Assumptions valid.
Print Assumptions ground.
