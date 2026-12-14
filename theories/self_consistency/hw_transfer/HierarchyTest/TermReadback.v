(** Compare the actual term-name atoms with Ackermann membership and
    equality. Each variable may denote an arbitrary closed name V^j(c). *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Language Names Arithmetic Standard Readback.
Import FirstOrder FunctionalSyntax Language.

Section Decode.
Context {n:nat} (e:Fin n -> nat) (env:nat -> term n).
Local Notation "'eval' t" := (Standard.number e (L.tm env t)) (at level 10).
Local Notation "'holds' p" := (Standard.sat e (read Carrier.cut env p)) (at level 10).
Definition field p := match eval (Names.depth p) with 0 => Names.code p | S _ => Names.top p end.
Definition value p := eval (field p).
Lemma base p : holds (Names.at_base p) <-> eval (Names.depth p)=0.
Proof. reflexivity. Qed.
Lemma by_value p f : holds (Names.by_value p f) <-> holds (f (field p)).
Proof.
 change (((holds (Names.at_base p) -> holds (f (Names.code p))) /\
   (~ holds (Names.at_base p) -> holds (f (Names.top p)))) <-> holds (f (field p))).
 rewrite base. unfold field. destruct (eval (Names.depth p)); intuition discriminate.
Qed.
Lemma valid p : holds (Names.valid p) <-> eval (Names.top p)=Readback.rank (eval (Names.code p)).
Proof.
 cbn [Names.valid read Standard.sat].
 rewrite Readback.cut_fiber. split;[tauto|intro h;split;[exact h|apply Standard.good_value]].
Qed.
Lemma bands p (ok:holds (Names.valid p)) :
 Standard.band (eval (Names.code p)) (eval (Names.top p)) /\
 Standard.band (eval (Names.top p)) (eval (Names.top p)) /\
 Standard.band (value p) (eval (Names.top p)).
Proof.
 apply valid in ok. unfold value,field.
 destruct (eval (Names.depth p));rewrite ok;repeat split;try apply Standard.hull_total;
 apply Standard.complete_rank with (x:=eval (Names.code p)),Standard.hull_total.
Qed.
Lemma value_V p (ok:holds (Names.valid p)) : value (Names.application p)=Readback.rank (value p).
Proof.
 change (eval (Names.top p)=Readback.rank (value p)).
 apply Standard.band_unique with (x:=value p);[apply (proj2 (proj2 (bands _ ok)))|apply Standard.hull_total].
Qed.
Theorem equality p q (hp:holds (Names.valid p)) (hq:holds (Names.valid q)) :
 holds (Names.named_equal p q) <-> value p=value q.
Proof.
 change ((eval (Names.top p)=eval (Names.top q) /\
  holds (Names.by_value p (fun x=>Names.by_value q (same x)))) <-> value p=value q).
 rewrite !by_value.
 split;[tauto|intro eq;split;[|exact eq]].
 apply Standard.band_unique with (x:=value p);[apply (proj2(proj2(bands _ hp)))|
 rewrite eq;apply (proj2(proj2(bands _ hq)))].
Qed.
Theorem membership p q (hp:holds (Names.valid p)) (hq:holds (Names.valid q)) :
 holds (Names.named_edge p q) <-> FiniteCodes.member (value p) (value q).
Proof.
 destruct (bands _ hp) as [P [PF PV]], (bands _ hq) as [Q [QF QV]].
 change ((holds (entry (Names.top p) (Names.top p) (Names.top q) (Names.top q)) /\
  (~ holds (Names.at_base q) \/ holds (Names.by_value p
   (fun x=>entry x (Names.top p) (Names.code q) (Names.top q))))) <-> FiniteCodes.member (value p) (value q)).
 rewrite base, by_value. cbn [read].
 rewrite (Standard.edge_value _ _ _ _ _ PF QF).

 rewrite (Standard.edge_value _ _ _ _ _ PV Q).
 pose proof (Standard.band_bit _ _ _ _ PF QF) as tiers.
 pose proof (Standard.band_bit _ _ _ _ PV Q) as raw.
 pose proof (Standard.band_bit _ _ _ _ PV QF) as full.
 unfold value at 2. unfold field.
 destruct (eval (Names.depth q));cbn;fold (value p) in *;intuition congruence.
Qed.
End Decode.

(** Independent standard-model control with two free set arguments. *)
Theorem hierarchy x y :
 FiniteCodes.member y (Readback.rank x) <->
 exists z,FiniteCodes.member z x /\ FiniteCodes.subset y (Readback.rank z).
Proof.
 set (k:=S(S x)).
 assert (fit:x<FiniteCodes.tower k) by (unfold k;pose proof(Arithmetic.height_le (S(S x)));lia).
 rewrite (Readback.rank_at k x fit), (FiniteCodes.hull_law k x y fit).
 split;intros [z [edge sub]];exists z;split;try exact edge;
 assert (z<FiniteCodes.tower k) as small by (pose proof(FiniteCodes.member_smaller _ _ edge);lia);
 now rewrite (Readback.rank_at k z small) in *.
Qed.
Print Assumptions value_V.
Print Assumptions equality.
Print Assumptions membership.
Print Assumptions hierarchy.
