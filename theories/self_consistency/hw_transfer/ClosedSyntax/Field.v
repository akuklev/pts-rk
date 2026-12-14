(** Bounded R readout of an Hw field. Only the table of standard place
    values is expanded with the external slot count. All word, slot,
    quotient, and digit registers in the readout are object variables. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Import Language.
From Uniform Require Validation GroundLogic.
From ModelPacking Require Reflection.
From ClosedSyntax Require Words.
Definition cell w p c :=
 witness 11 (V c)
   (Both (Le (Times (V 11) (N p)) (V c))
     (Both (Not (Le (Times (Next(V 11)) (N p)) (V c)))
       (Both (Le (Next(V 9)) (N (Words.power w)))
         (witness 12 (V c)
           (Eq (V 11) (Plus (Times (V 12) (N (Words.power w))) (V 9))))))).
Fixpoint field w s c :=
 match s with
 | 0 => Bot
 | S j => Either (field w j c)
     (Both (Eq (V 8) (N j)) (cell w (Words.power (w*j)) c))
 end.
Lemma bounded_cell w p c (live:c<11) : Reflection.bounded (cell w p c).
Proof. unfold cell,Not;repeat first [apply Reflection.b_ex|apply Reflection.b_eq|
 apply Reflection.b_le|apply Reflection.b_both|apply Reflection.b_arr|apply Reflection.b_bot|lia].
Defined.
Lemma bounded w s c (live:c<11) : Reflection.bounded(field w s c).
Proof. induction s;cbn [field];[apply Reflection.b_bot|].
 apply Reflection.b_either;[exact IHs|apply Reflection.b_both;[apply Reflection.b_eq|apply bounded_cell,live]].
Defined.

Local Lemma quotient c p q (pos:0<p) :
 q*p<=c /\ c < (S q)*p <-> q=c/p.
Proof.
 split.
 - intros [lo hi]. apply Nat.div_unique with (r:=c-q*p);nia.
 - intro eqn;subst. pose proof (Nat.div_mod c p ltac:(lia)).
   pose proof (Nat.mod_upper_bound c p ltac:(lia));nia.
Qed.
Lemma cell_read v w p c (live:c<11) (pos:0<p) :
 Validation.holds v(cell w p c) <-> v 9 = (v c / p) mod Words.power w.
Proof.
 assert(c11:(c=?11)=false) by (apply Nat.eqb_neq;lia).
 assert(c12:(c=?12)=false) by (apply Nat.eqb_neq;lia).
 unfold cell. cbn [witness Not Validation.holds GroundLogic.value].
 unfold set; rewrite c11,c12;cbn.
 pose proof (Words.power_pos w) as base.
 split.
 - intros [q [_ [lo [hi [digit [h [_ exactq]]]]]]].
   assert(Q:q=v c/p) by (apply quotient;lia).
   subst q. apply Nat.mod_unique with (q:=h);nia.
 - intro digit. set (q:=v c/p) in *.
   destruct (proj2 (quotient (v c) p q pos) eq_refl) as [lo hi].
   exists q. split;[nia|]. split;[exact lo|]. split;[lia|].
   pose proof (Nat.mod_upper_bound q (Words.power w) ltac:(lia)).
   pose proof (Nat.div_mod q (Words.power w) ltac:(lia)).
   split;[lia|]. exists (q/Words.power w);split;nia.
Qed.
Theorem read v w s c (live:c<11) :
 Validation.holds v(field w s c) <-> v 8<s /\ v 9=Words.digit w (v c) (v 8).
Proof.
 induction s as [|s ih];cbn [field Validation.holds GroundLogic.value];[lia|].
 rewrite ih,cell_read by (first [exact live|apply Words.power_pos]).
 rewrite <-Words.arithmetic. split.
 - intros [[less digit]|[last digit]];split;try lia;congruence.
 - intros [less digit]. destruct (Nat.eq_dec (v 8) s) as [same|apart].
   + right;split;[exact same|now rewrite <-same].
   + left;split;[lia|exact digit].
Qed.
Print Assumptions read.
