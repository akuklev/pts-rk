(** Name finitely many observations in a model with setoid equality.
    The initial three names are actual sums, products and powers of two
    of the same two standard inputs. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import HSetSemantics EARelationalSemantics.
Import ListNotations.
Unset Implicit Arguments.

Definition samples : list (nat*nat) := [(0,0);(0,1);(0,2);(1,2);(2,2)].

Section Names.
Variable M : ea_rel_structure.
Variable alg : er_algebra M.
Variable classic : h_classical.
Local Abbreviation E := (er_equality M).
Local Abbreviation entry := (er_carrier M * nat)%type.

Definition faithful (book:list entry) := forall x i y j,
 In (x,i) book -> In (y,j) book -> (E x y <-> i=j).
Definition ceiling (book:list entry) k := forall x i,In (x,i) book -> i<=k.

Lemma add_name book x i (old:faithful book)
 (row:forall y j, In (y,j) book -> (E x y <-> i=j)):
 faithful ((x,i)::book).
Proof.
 intros a s b t [same|left] [other|right].
 - inversion same;inversion other;subst;split;auto using er_eq_refl.
 - inversion same;subst;apply row,right.
 - inversion other;subst. specialize(row a s left).
   split;intro h;[symmetry;apply row|apply er_eq_sym;[exact alg|apply row;symmetry;exact h]].
   now apply er_eq_sym.
 - exact(old _ _ _ _ left right).
Qed.

Lemma fresh_name book k x (old:faithful book)(cap:ceiling book k):
 exists i,i<=S k /\ faithful ((x,i)::book).
Proof.
 destruct(classic ((exists y j,In(y,j)book /\ E x y) \/
                  ~(exists y j,In(y,j)book /\ E x y)) ltac:(tauto))
 as [(y & j & member & eq)|absent].
 - exists j;split;[specialize(cap _ _ member);lia|].
   apply add_name;[exact old|]. intros z l seen. rewrite <- (old _ _ _ _ member seen).
   split;intro h;eapply er_eq_trans;[exact alg|apply er_eq_sym; eassumption|exact h|
     exact alg|exact eq|exact h].
 - exists (S k);split;[lia|]. apply add_name;[exact old|].
   intros y j member;specialize(cap _ _ member);split;[intro hit;exfalso;apply absent;eauto|lia].
Qed.

Lemma three a i b j c k
 (ab:E a b <-> i=j) (ac:E a c <-> i=k) (bc:E b c <-> j=k):
 faithful [(a,i);(b,j);(c,k)].
Proof.
 repeat apply add_name;unfold faithful in *;cbn [In];
 intros;repeat match goal with H : _ \/ _ |- _ => destruct H end;
 try contradiction;repeat match goal with H : (_,_) = (_,_) |- _ => inversion H;clear H end;
 subst;assumption.
Qed.

Lemma calibration a b c :
 exists x y, In (x,y) samples /\
   faithful [(a,x+y);(b,x*y);(c,2^x)].
Proof.
 assert (em:forall P:Prop,P \/ ~P) by (intro P;apply classic;tauto).
 destruct (em(E a b)) as [ab|ab], (em(E a c)) as [ac|ac], (em(E b c)) as [bc|bc].
 all:try solve[exfalso;apply bc;eapply er_eq_trans;[exact alg|apply er_eq_sym; eassumption|exact ac]].
 all:try solve[exfalso;apply ac;eapply er_eq_trans;eassumption].
 all:try solve[exfalso;apply ab;eapply er_eq_trans;[exact alg|exact ac|apply er_eq_sym;eassumption]].
 - exists 2,2.
   split;[cbn;tauto|apply three;cbn;intuition congruence].
 - exists 0,0.
   split;[cbn;tauto|apply three;cbn;intuition congruence].
 - exists 0,1.
   split;[cbn;tauto|apply three;cbn;intuition congruence].
 - exists 1,2.
   split;[cbn;tauto|apply three;cbn;intuition congruence].
 - exists 0,2.
   split;[cbn;tauto|apply three;cbn;intuition congruence].
Qed.

(** Retain all initial names. Each extra output needs at most one new name. *)
Lemma outputs n (values:nat->er_carrier M) initial bound
 (first:faithful initial)(cap:ceiling initial bound):
 exists (labels:nat->nat) book, faithful book /\ incl initial book /\
   (forall j,j<n -> In(values j,labels j)book) /\ ceiling book (bound+n).
Proof.
 induction n as [|n ih].
 - exists (fun _=>0),initial;rewrite Nat.add_0_r;split;[exact first|].
   split;[apply incl_refl|split;[intros;lia|exact cap]].
 - destruct ih as (label & book & old & kept & in_book & size).
   destruct(fresh_name book _ (values n) old size) as [i [fit good]].
   exists (fun j=>if Nat.eq_dec j n then i else label j),((values n,i)::book).
   split;[exact good|]. split;[intros pair present;right;apply kept,present|].
   split.
   + intros j below;destruct(Nat.eq_dec j n) as [->|ne];[left;reflexivity|right;apply in_book;lia].
   + intros x j [same|seen];[inversion same;lia|specialize(size _ _ seen);lia].
Qed.
End Names.
Print Assumptions calibration.
Print Assumptions outputs.
