(** A small second-order language, shared literally by the PTS compiler
    and the arithmetic interpretation. Predicate binders have arity two. *)
From Stdlib Require Import Arith.PeanoNat.
Unset Implicit Arguments.
Inductive term := name (i:nat) | zero | next(t:term) | sum(a b:term).
Inductive formula := test(i:nat)(x y:term) | arrow(a b:formula) | number(a:formula) | relation(a:formula).

Definition double_step := arrow (test 0 (name 1) (name 0))
                                (test 0 (next (name 1)) (sum (name 0) (name 0))).
Definition pow a b :=
 relation (arrow (test 0 zero (next zero)) (arrow (number (number double_step)) (test 0 a b))).
Definition tower_step := arrow (test 0 (name 2) (name 1))
   (arrow (pow (name 1) (name 0)) (test 0 (next (name 2)) (name 0))).
Definition tower a b :=
 relation (arrow (test 0 zero zero) (arrow (number (number (number tower_step))) (test 0 a b))).

Definition push {X} (x:X)(v:nat->X)i:=match i with 0=>x|S j=>v j end.
Section Semantics.
Context {X:Type}(z:X)(s:X->X)(plus:X->X->X).
Variable allowed:(X->X->Prop)->Prop.
Fixpoint value (e:nat->X) t:=match t with
 | name i=>e i |zero=>z | next t=>s(value e t)|sum a b=>plus(value e a)(value e b) end.
Fixpoint interpret e (q:nat->X->X->Prop) p:Prop:=match p with
 | test i a b=>q i(value e a)(value e b)
 | arrow a b=>interpret e q a ->interpret e q b
 | number a=>forall x,interpret(push x e)q a
 | relation a=>forall R,allowed R->interpret e(push R q)a end.
Definition exponential (a b:X) :=forall R,allowed R->R z(s z)->
 (forall i u,R i u->R(s i)(plus u u))->R a b.
Definition iterate (a b:X) :=forall R,allowed R->R z z->
 (forall i u v,R i u->exponential u v->R(s i)v)->R a b.
Lemma read_pow e q a b:interpret e q(pow a b)<->exponential(value e a)(value e b).
Proof. reflexivity. Qed.
Lemma read_tower e q a b:interpret e q(tower a b)<->iterate(value e a)(value e b).
Proof. reflexivity. Qed.
End Semantics.
Print Assumptions read_tower.
