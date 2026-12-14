(** All inputs to reset and readback are quantified in R. The width and the
    number of physical fields are external parameters. The exponent fixes
    the numeral budget; the bounded computation itself only uses + and *. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Uniform Require Import Language GroundLogic.
From Uniform Require Validation.
From ModelPacking Require Reflection.
From ClosedSyntax Require Words Field.
Local Abbreviation holds := Validation.holds.
Definition inside i body := within i (V 1) (Arr (Not(Eq(V i)(V 1))) body).
Definition iff_ A B := Both (Arr A B) (Arr B A).
Definition present w s c := inside 8 (witness 9 (V 2)
  (Both (Le(Next(V 9))(N w)) (Field.field w s c))).
Definition result w s := Both
  (inside 8 (within 9 (V 2)
    (iff_ (Field.field w s 7)
      (Either (Both (Eq(V 8)(V 5)) (Eq(V 9)(V 6)))
              (Both (Not(Eq(V 8)(V 5))) (Field.field w s 4))))))
  (Arr (Both (present w s 4) (Le(Next(V 6))(N w))) (present w s 7)).
Definition program w s := within 4 (V 0) (inside 5 (within 6 (V 2)
  (witness 7 (V 3) (result w s)))).
Definition bank w s out i := match i with
 | 0 => Words.fee w s | 1 => s | 2 => Nat.pred (Words.power w) | 3 => out | _=>0 end.
Local Ltac bounds := repeat first [apply Reflection.b_all|apply Reflection.b_ex|
  apply Reflection.b_eq|apply Reflection.b_le|apply Reflection.b_either|
  apply Reflection.b_both|apply Reflection.b_arr|apply Reflection.b_bot|
  apply Field.bounded;lia|discriminate].
Lemma bounded w s : Reflection.bounded (program w s).
Proof. unfold program,result,present,inside,iff_,Not;bounds. Defined.

Lemma present_at v w s c (word:c=4 \/ c=7) (slots:v 1=s)
    (digits:v 2=Nat.pred(Words.power w)) :
 holds v(present w s c) <-> forall j,j<s -> Words.digit w(v c)j<w.
Proof.
  unfold present,inside. rewrite Reflection.all_eval by discriminate.
  split.
  - intros offered j live. specialize(offered j ltac:(lia)).
    destruct (offered ltac:(change(j<>v 1);lia)) as [d [fit [small field]]].
    apply Field.read in field as [_ exactd] ;[|lia].
    change (S d<=w) in small. destruct word as [->| ->];[change (d=Words.digit w (v 4) j) in exactd|change (d=Words.digit w (v 7) j) in exactd];lia.
  - intros all j fit different. change (j<>v 1) in different.
    assert(live:j<s) by lia. set (d:=Words.digit w(v c)j).
    exists d. cbn [holds value]; split.
    + change (d<=v 2). pose proof(Words.digit_small w(v c)j);unfold d;lia.
    + split;[change(S d<=w);specialize(all j live);unfold d;lia|].
      apply Field.read;[lia|]. destruct word as [->| ->];split;[exact live|reflexivity|exact live|reflexivity].
Qed.

Local Lemma install v w s (slots:v 1=s) (base:v 2=Nat.pred(Words.power w))
 (index:v 5<s) (letter:v 6<Words.power w)
 (written:v 7=Words.reset w s(v 4)(v 5)(v 6)) : holds v(result w s).
Proof.
  split.
  - unfold inside. rewrite Reflection.all_eval by discriminate.
    intros j fit different. change(j<>v 1) in different. assert(live:j<s) by lia.
    rewrite Reflection.all_eval by discriminate. intros d small.
    unfold iff_;cbn [holds]. rewrite !Field.read by lia.
    change ((j<s /\ d=Words.digit w(v 7)j ->
         j=v 5 /\ d=v 6 \/ j<>v 5 /\ (j<s /\ d=Words.digit w(v 4)j)) /\
        (j=v 5 /\ d=v 6 \/ j<>v 5 /\ (j<s /\ d=Words.digit w(v 4)j) ->
         j<s /\ d=Words.digit w(v 7)j)).
    rewrite written,Words.readback by assumption. unfold Words.replaced.
    destruct(Nat.eqb_spec j(v 5));tauto.
  - intros [old ok]. apply (proj2(present_at v w s 7 (or_intror eq_refl) slots base)).
    intros j live. rewrite written,Words.readback by assumption. unfold Words.replaced.
    destruct(j=?v 5);[change (S(v 6)<=w) in ok;lia|].
    exact(proj1(present_at v w s 4 (or_introl eq_refl) slots base) old j live).
Qed.

Theorem realized w s out (room:Words.fee w s<=out) :
 holds (bank w s out)(program w s).
Proof.
  unfold program. rewrite Reflection.all_eval by discriminate. intros c fit.
  unfold inside. rewrite Reflection.all_eval by discriminate. intros i up ne.
  change(i<=s) in up. change(i<>s) in ne.
  rewrite Reflection.all_eval by discriminate. intros x val.
  change (x<=Nat.pred(Words.power w)) in val. assert (small:x<Words.power w) by (pose proof(Words.power_pos w);lia).
  rewrite Reflection.ex_eval by discriminate. exists (Words.reset w s c i x).
  split;[change (Words.reset w s c i x<=out);eapply Nat.le_trans;[apply Words.cost,small|exact room]|].
  apply install;[reflexivity|reflexivity|change(i<s);lia|exact small|reflexivity].
Qed.
Theorem run w s : proves (bank w s (Words.fee w s))(program w s).
Proof. apply (proj1(Reflection.ground _ (bounded w s) _)),realized;lia. Qed.

(** A two-slot assignment over the honest domain {0,1}. Changing the high
    slot of the empty word to 1 costs 4, already exceeding the bound 3. *)
Theorem small_bank_fails : rejects (bank 2 2 3)(program 2 2).
Proof.
 apply (proj2(Reflection.ground _ (bounded 2 2) _)).
 intro all. specialize(all 0 ltac:(vm_compute;lia) 1 ltac:(vm_compute;lia)
   ltac:(change(1<>2);discriminate) 1 ltac:(vm_compute;lia)).
 destruct all as [u [size [row _]]]. change(u<=3) in size.
 specialize(row 1 ltac:(vm_compute;lia) ltac:(change(1<>2);discriminate) 1 ltac:(vm_compute;lia)).
 destruct row as [_ back].
 specialize(back (or_introl (conj eq_refl eq_refl))).
 apply Field.read in back as [_ digit];[|lia]. change (1=Words.digit 2 u 1) in digit.
 destruct u as [|[|[|[|u]]]];try discriminate;lia.
Qed.
Print Assumptions run.
Print Assumptions small_bank_fails.
