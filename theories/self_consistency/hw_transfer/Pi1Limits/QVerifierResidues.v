(** Construct the beta tapes of the ordinary verifier. This is native
    arithmetic and uses the constructive extended-Euclidean CRT in Stdlib.
    The dividend is reduced below the product of the actual moduli. *)
From Stdlib Require Import Lists.List ZArith.ZArith ZArith.Zcong Lia.
Import ListNotations.
Local Open Scope Z_scope.
Unset Implicit Arguments.

Fixpoint factorial n : Z := match n with
 | O=>1 | S k=>Z.of_nat(S k)*factorial k end.
Lemma factorial_positive n : 0<factorial n.
Proof. induction n;cbn [factorial];lia || nia. Qed.
Lemma factorial_divides k n : (0<k<=n)%nat -> (Z.of_nat k | factorial n).
Proof.
 induction n as [|n IH];intro h;[lia|];cbn [factorial].
 destruct(Nat.eq_dec k (S n)) as [->|ne];[apply Z.divide_factor_l|apply Z.divide_mul_r,IH;lia].
Qed.
Definition modulus d i := 1+Z.of_nat(S i)*d.
Fixpoint volume d i n := match n with
 | O=>1 | S k=>modulus d i*volume d (S i) k end.
Lemma volume_positive d i n : 0<=d -> 0<volume d i n.
Proof. revert i;induction n;intros i hd;cbn [volume];[lia|].
 specialize(IHn (S i) hd);unfold modulus;nia. Qed.
Lemma volume_factor d i j n : (j<n)%nat -> (modulus d (i+j) | volume d i n).
Proof.
 revert i j;induction n as [|n IH];intros i [|j] hj;try lia;cbn [volume].
 - rewrite Nat.add_0_r;apply Z.divide_factor_l.
 - replace (i+S j)%nat with (S i+j)%nat by lia;apply Z.divide_mul_r,IH;lia.
Qed.
Definition spacing n cap:=factorial n*(1+cap).
Lemma distinct_moduli n cap i j : (i<j<n)%nat ->
 Z.coprime (modulus(spacing n cap)i) (modulus(spacing n cap)j).
Proof.
 intro range. destruct(factorial_divides (j-i) n ltac:(lia)) as [v fv].
 set(d:=spacing n cap). set(b:=v*(1+cap)).
 assert (diff:d=(Z.of_nat j-Z.of_nat i)*b).
 { unfold d,b,spacing;rewrite fv,Nat2Z.inj_sub by lia;ring. }
 apply Z.bezout_1_gcd;unfold Z.Bezout.
 set(a:=Z.of_nat(S i)). exists(1-a*d-a*a*b),(a*a*b).
 unfold modulus;fold a;replace (Z.of_nat(S j)) with (a+(Z.of_nat j-Z.of_nat i)) by (unfold a;lia).
 rewrite diff;ring.
Qed.
Lemma coprime_block n cap i j len : (i<j)%nat -> (j+len<=n)%nat ->
 Z.coprime (modulus(spacing n cap)i)(volume(spacing n cap)j len).
Proof.
 revert j;induction len as [|len IH];intros j ij room;cbn [volume].
 - apply Z.gcd_1_r.
 - apply Z.coprime_mul_r;[apply distinct_moduli|apply IH];lia.
Qed.

Fixpoint dividend d i (rows:list Z) := match rows with
 | []=>0 | v::rest=>
 let m:=modulus d i in let prod:=volume d (S i) (length rest) in
 Z.combinecong m prod v (dividend d (S i) rest) mod (m*prod) end.
Lemma dividend_range d i rows : 0<=d -> 0<=dividend d i rows<volume d i (length rows).
Proof.
 intros hd;destruct rows;[cbn;lia|].
 cbn [dividend volume length];apply Z.mod_pos_bound, Z.mul_pos_pos;[unfold modulus;nia|apply volume_positive;lia].
Qed.
Lemma division_at n cap rows i j v (room:(i+length rows<=n)%nat)
 (bounds:Forall (fun v=>0<=v<=cap) rows) (atj:nth_error rows j=Some v) :
 let d:=spacing n cap in dividend d i rows mod modulus d (i+j)=v.
Proof.
 intros d;revert i j v room atj;induction bounds as [|u rows uv bounds IH];intros i j v room atj.
 - destruct j;discriminate.
 - set(m:=modulus d i);set(prod:=volume d (S i)(length rows)).
   assert(hd:cap<d) by (unfold d,spacing;pose proof(factorial_positive n);nia).
   assert(coprime:Z.coprime m prod) by (apply coprime_block;cbn in room;lia).
   destruct(Z.combinecong_sound_coprime m prod u (dividend d (S i) rows) coprime) as [first rest].
   change ((Z.combinecong m prod u (dividend d (S i) rows) mod (m*prod)) mod modulus d (i+j)=v).
   destruct j as [|j].
   + cbn in atj;injection atj as <-;rewrite Nat.add_0_r;fold m.
     rewrite Z.mod_mod_divide by apply Z.divide_factor_l;rewrite first;apply Z.mod_small.
     unfold m,modulus;nia.
   + change (nth_error rows j=Some v) in atj.
     replace (i+S j)%nat with (S i+j)%nat by lia.
     assert(hj:(j<length rows)%nat) by (apply nth_error_Some;congruence).
     pose proof(volume_factor d (S i) j (length rows) hj) as divides;fold prod in divides.
     rewrite Z.mod_mod_divide by (apply Z.divide_mul_r,divides).
     rewrite <- (Z.mod_mod_divide (Z.combinecong m prod u (dividend d (S i) rows)) prod _ divides),rest,
       Z.mod_mod_divide by exact divides.
     apply IH;[cbn in room;lia|exact atj].
Qed.
Definition maximum := fold_right Z.max 0.
Lemma maximum_bounds rows : Forall (fun v=>0<=v) rows -> Forall (fun v=>0<=v<=maximum rows) rows.
Proof.
 intro h;induction h as [|v vs hv h IH];constructor.
 - cbn [maximum fold_right];split;[exact hv|apply Z.le_max_l].
 - cbn [maximum fold_right];eapply Forall_impl;[|exact IH];cbn;intros y [lo hi].
   split;[exact lo|eapply Z.le_trans;[exact hi|apply Z.le_max_r]].
Qed.
Theorem make_tape rows (positive:Forall (fun v=>0<=v) rows):
 let d:=spacing (length rows)(maximum rows) in let c:=dividend d 0 rows in
 0<=c<volume d 0 (length rows) /\
 forall i v,nth_error rows i=Some v -> c mod modulus d i=v.
Proof.
 intros d c;assert (cap:0<=maximum rows) by (destruct rows;[reflexivity|cbn [maximum fold_right];
  inversion positive;subst;eapply Z.le_trans;[eassumption|apply Z.le_max_l]]).
 split;[apply dividend_range;unfold d,spacing;pose proof(factorial_positive(length rows));nia|].
 intros i v atv;exact(division_at (length rows)(maximum rows) rows 0 i v ltac:(lia)
 (maximum_bounds rows positive) atv).
Qed.
Print Assumptions make_tape.
