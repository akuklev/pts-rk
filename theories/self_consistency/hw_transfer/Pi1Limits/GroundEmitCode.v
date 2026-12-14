(** Mixed blocks of uniform radix. Syntax and the finite domain determine
    all block lengths, including the zero-length falsity instruction. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Pi1Limits Require Import GroundEmitTape.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint digits top p := match p with
 | factor _ => 2 | bottom => 0
 | arr l r | both l r => digits top l + digits top r
 | all l => S top * digits top l end.

Definition radix b := S (S b).
Definition space top b p := radix b ^ digits top p.
Definition pack u := fold_right (fun d rest:nat=>d+u*rest) 0.
Fixpoint digit u code i := match i with
 | 0 => code mod u | S j => digit u (code/u) j end.
Fixpoint encode top b p : tape p -> nat := match p return tape p -> nat with
 | factor _ => fun t=>fst t+radix b*snd t | bottom => fun _=>0
 | arr l r | both l r => fun t=>encode top b l (fst t)+space top b l*encode top b r (snd t)
 | all l => fun ts=>pack (space top b l) (map (encode top b l) ts) end.
Fixpoint unpack top b p code : tape p := match p with
 | factor _ => (code mod radix b,code / radix b) | bottom=>tt
 | arr l r | both l r => let u:=space top b l in
     (unpack top b l (code mod u),unpack top b r (code/u))
 | all l => map (fun i=>unpack top b l (digit (space top b l) code i)) (seq 0 (S top)) end.

Lemma split_digit u d r (small:d<u) :
 (d+u*r) mod u=d /\ (d+u*r)/u=r.
Proof.
 split;[symmetry;apply (Nat.mod_unique _ _ r)|symmetry; apply (Nat.div_unique _ _ _ d)];lia.
Qed.
Lemma space_pos top b p : 0<space top b p.
Proof. unfold space,radix;pose proof (Nat.pow_nonzero (S(S b)) (digits top p) ltac:(lia));lia. Qed.

Lemma pack_limit u xs : 0<u -> Forall (fun n=>n<u) xs -> pack u xs<u^length xs.
Proof.
 intros pos good;induction good;[cbn;lia|].
 cbn [pack fold_right length Nat.pow] in *;nia.
Qed.
Lemma digit_at u xs i : Forall (fun n=>n<u) xs -> i<length xs ->
 digit u (pack u xs) i=nth i xs 0.
Proof.
 intros fit;revert i;induction fit as [|x xs hx fit ih];intros [|i] hi;try solve [cbn in hi;lia].
 - apply (proj1 (split_digit u x (pack u xs) hx)).
 - cbn [pack fold_right digit nth]; rewrite (proj2 (split_digit u x (pack u xs) hx)).
   apply ih;cbn in hi;lia.
Qed.

Theorem emitted top c b p : forall e,
 let t:=write top c b p e in
 encode top b p t<space top b p /\ unpack top b p (encode top b p t)=t.
Proof.
 induction p as [id| |l ih r jh|l ih r jh|l ih]; intros e;cbn zeta.
 - pose proof (F.division c b id e) as [eqn rsmall]. pose proof (F.positive c id e).
   assert (qs:F.quotient c b id e<radix b) by (unfold radix;nia).
   assert (rs:F.remainder c b id e<radix b) by (unfold radix;lia).
   split;cbn [write encode fst snd unpack].
   + unfold space;cbn [digits Nat.pow];nia.
   + now destruct (split_digit _ _ (F.remainder c b id e) qs) as [-> ->].
 - split;[exact (Nat.lt_0_succ 0)|reflexivity].
 - destruct (ih e) as [ls left],(jh e) as [rs right];cbn [write unpack encode fst snd].
   rewrite (proj1 (split_digit _ _ _ ls)),(proj2 (split_digit _ _ _ ls)),left,right.
   split;[unfold space in *;cbn [digits];rewrite Nat.pow_add_r;nia|reflexivity].
 - destruct (ih e) as [ls left],(jh e) as [rs right];cbn [write unpack encode fst snd].
   rewrite (proj1 (split_digit _ _ _ ls)),(proj2 (split_digit _ _ _ ls)),left,right.
   split;[unfold space in *;cbn [digits];rewrite Nat.pow_add_r;nia|reflexivity].
 - pose (child:=fun i=>write top c b l (i+e*S top)).
   pose (blocks:=map (fun i=>encode top b l (child i)) (seq 0 (S top))).
   assert (fit:Forall (fun n=>n<space top b l) blocks).
   { apply Forall_forall;intros x h;apply in_map_iff in h as [i [<- _]];apply ih. }
   cbn [write unpack encode];rewrite map_map;fold child;fold blocks.
   split.
   + pose proof (pack_limit _ _ (space_pos top b l) fit) as bound.
     unfold blocks in bound;rewrite length_map,length_seq in bound.
     unfold space in *;cbn [digits];rewrite (Nat.mul_comm (S top) (digits top l)),Nat.pow_mul_r;exact bound.
   + apply map_ext_in;intros i hi;apply in_seq in hi.
     rewrite digit_at; [|exact fit|unfold blocks;rewrite length_map,length_seq;lia].
     unfold blocks;rewrite at_position by lia; apply ih.
Qed.

Fixpoint fields p := match p with
 | factor _=>2 | bottom=>0 | arr l r | both l r=>fields l+fields r | all l=>fields l end.
Fixpoint depth p := match p with
 | all l=>S(depth l) | arr l r | both l r=>Nat.max (depth l)(depth r) | _=>0 end.
Theorem length_bound top p : digits top p <= fields p * S top ^ depth p.
Proof.
 induction p;cbn [digits fields depth];try solve [cbn [Nat.pow];lia].
 - assert (l:S top^depth p1<=S top^Nat.max(depth p1)(depth p2))
     by (apply Nat.pow_le_mono_r;lia).
   assert (r:S top^depth p2<=S top^Nat.max(depth p1)(depth p2))
     by (apply Nat.pow_le_mono_r;lia). nia.
 - assert (l:S top^depth p1<=S top^Nat.max(depth p1)(depth p2))
     by (apply Nat.pow_le_mono_r;lia).
   assert (r:S top^depth p2<=S top^Nat.max(depth p1)(depth p2))
     by (apply Nat.pow_le_mono_r;lia). nia.
 - cbn [Nat.pow];nia.
Qed.

Corollary numeric_bound top c b p e :
 encode top b p (write top c b p e) < radix b ^ (fields p * S top ^ depth p).
Proof.
 eapply Nat.lt_le_trans;[apply emitted|]. unfold space;apply Nat.pow_le_mono_r;
 [unfold radix;lia|apply length_bound].
Qed.
Print Assumptions emitted.
Print Assumptions numeric_bound.
