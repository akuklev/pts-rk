From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import HSetoidSemantics.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From TableHierarchy Require Check Language.
From LogicalReplay Require Import Finite.
Module H := Hw.Syntax.
Module L := TableHierarchy.Language.
Module Q := TableHierarchy.Check.
Definition reg i := 20+i.
Definition sat v q := Validation.holds v (Q.expand q).
Definition physical (b v:bank) := forall i,i<4 -> v i=b i.
Definition keeps (v:bank) f (w:bank) g := f<=g /\ forall i,i<reg f -> w i=v i.
Definition assigned b v f names (rho:hs_valuation(model b)) :=
 forall i,names i<f /\ v(reg(names i))=val(rho i).
Lemma keep_self v f : keeps v f v f.
Proof. split;[lia|reflexivity]. Qed.
Lemma keep_step v f x : keeps v f (set v (reg f) x) (S f).
Proof. split;[lia|]. intros i fit;unfold set;rewrite (proj2(Nat.eqb_neq i (reg f)) ltac:(lia));reflexivity. Qed.
Lemma at_new (v:bank) f x : set v (reg f) x (reg f)=x.
Proof. unfold set;now rewrite Nat.eqb_refl. Qed.
Lemma keep_after v f w g u j : keeps v f w g -> keeps w g u j -> keeps v f u j.
Proof. intros [fg old] [gj later];split;[lia|]. intros i fit;rewrite later;[now apply old|unfold reg in *;lia]. Qed.
Lemma physical_after b v f w g : physical b v -> keeps v f w g -> physical b w.
Proof. intros ok [_ same] i fit;rewrite same;[now apply ok|unfold reg;lia]. Qed.
Lemma named_after b v f w g names rho : assigned b v f names rho -> keeps v f w g -> assigned b w g names rho.
Proof. intros ok [le same] i;destruct(ok i) as [fit R];split;[lia|rewrite same;[exact R|unfold reg;lia]]. Qed.
Lemma pushed b v f names rho x (fit:x<=b 0) : assigned b v f names rho ->
 assigned b (set v(reg f)x)(S f)(L.push f names)(hs_extend (model b)(at_ b x fit)rho).
Proof.
 intros A [|i];[split;[cbn;lia|apply at_new]|].
 exact(named_after b v f _ _ _ _ A (keep_step v f x) i).
Qed.
Lemma image_at b v x y (area:physical b v) :
 sat v(Q.vh x y)<->edge b (v(reg x))(v(reg y)).
Proof. unfold sat,Q.vh;cbn [Q.expand Q.field]. rewrite Validation.row_iff
 by (first[discriminate|intros;reflexivity]). rewrite(area 1 ltac:(lia)),(area 3 ltac:(lia));reflexivity. Qed.
Lemma member_at b v x y (area:physical b v) :
 sat v(Q.mem x y)<->member b (v(reg x))(v(reg y)).
Proof. unfold sat,Q.mem;cbn [Q.expand Q.field]. rewrite Validation.row_iff
 by (first[discriminate|intros;reflexivity]). rewrite(area 1 ltac:(lia)),(area 2 ltac:(lia));reflexivity. Qed.
