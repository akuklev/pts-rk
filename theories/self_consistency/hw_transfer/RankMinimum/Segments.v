(** Relativize the actual numerical register formulas to an initial segment.
    Full truth is used only in the ambient structure. *)
From Stdlib Require Import Arith.PeanoNat.
From Uniform Require Import Language.
From Uniform Require Validation.
From ModelPacking Require Reflection.

Record arithmetic := Arithmetic {
  carrier : Type;
  origin : carrier;
  succ : carrier -> carrier;
  plus : carrier -> carrier -> carrier;
  times : carrier -> carrier -> carrier;
  below : carrier -> carrier -> Prop
}.
Arguments origin {_}.
Arguments succ {_}.
Arguments plus {_}.
Arguments times {_}.
Arguments below {_}.
Fixpoint numeral {M:arithmetic} (n:nat) : carrier M := match n with O=>origin | S k=>succ(numeral k) end.
Fixpoint val {M} (v:nat->carrier M) t := match t with
| V i=>v i | N k=>numeral k | Next t=>succ(val v t)
| Plus t u=>plus(val v t)(val v u) | Times t u=>times(val v t)(val v u) end.
Fixpoint holds {M} (D:carrier M->Prop) (v:nat->carrier M) s : Prop := match s with
| Eq t u=>val v t=val v u | Le t u=>below(val v t)(val v u) | Bot=> False
| Both p q=>holds D v p /\ holds D v q | Either p q=>holds D v p \/ holds D v q
| Arr p q=>holds D v p -> holds D v q
| All i p=>forall x,D x->holds D(set v i x)p
| Ex i p=>exists x,D x /\ holds D(set v i x)p end.
Definition full {M} (_:carrier M):Prop:=True.
Record initial {M} (D:carrier M->Prop) : Prop := Initial {
 standard : forall n,D(numeral n);
 successor : forall x,D x->D(succ x);
 addition : forall x y,D x->D y->D(plus x y);
 multiplication : forall x y,D x->D y->D(times x y);
 down : forall x y,below x y->D y->D x
}.
Definition inside {M} (D:carrier M->Prop)(v:nat->carrier M):=forall i,D(v i).
Lemma update {M} D (v:nat->carrier M) i x:inside D v->D x->inside D(set v i x).
Proof. intros h a j;unfold set;destruct(j=?i);auto. Qed.

Theorem bounded_absolute {M} D (cut:@initial M D) s (b:Reflection.bounded s):
 forall v,inside D v -> (holds D v s <-> holds full v s).
Proof.
 induction b;intros v h;try reflexivity.
 - cbn [holds];rewrite IHb1,IHb2 by assumption;reflexivity.
 - cbn [holds];rewrite IHb1,IHb2 by assumption;reflexivity.
 - cbn [holds];rewrite IHb1,IHb2 by assumption;reflexivity.
 - cbn [within holds val]. unfold set at 1 2 4 5.
   rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq k i)(not_eq_sym n)).
   split;intros f x dx bound.
   + assert(d:D x)by(eapply (down _ cut);[exact bound|apply h]).
     apply (IHb _ (update D v i x h d)),f;assumption.
   + apply (IHb _ (update D v i x h dx)),f;[exact I|assumption].
 - cbn [witness holds val]. unfold set at 1 2 4 5.
   rewrite Nat.eqb_refl,(proj2(Nat.eqb_neq k i)(not_eq_sym n)).
   split;intros [x [dx [bnd body]]];exists x.
   + repeat split;[exact bnd|apply(IHb _ (update D v i x h dx)),body].
   + assert(d:D x)by(eapply(down _ cut);[exact bnd|apply h]).
     split;[exact d|split;[exact bnd|apply(IHb _ (update D v i x h d)),body]].
Qed.

Definition naturals := Arithmetic nat 0 S Nat.add Nat.mul le.
Lemma std_val v t : @val naturals v t=Uniform.GroundLogic.value v t.
Proof. induction t;cbn;try congruence. induction k;cbn;congruence. Qed.
Lemma std_truth v s : @holds naturals full v s <-> Validation.holds v s.
Proof. revert v;induction s;intros v;cbn [holds Validation.holds]; try solve [rewrite !std_val;reflexivity | reflexivity | rewrite IHs1,IHs2;reflexivity].
 - split;intros h x;[apply IHs,h;exact I|intro;apply IHs,h].
 - split;[intros [x [_ h]];exists x;apply IHs,h|intros [x h];exists x;split;[exact I|apply IHs,h]].
Qed.
Print Assumptions bounded_absolute.
