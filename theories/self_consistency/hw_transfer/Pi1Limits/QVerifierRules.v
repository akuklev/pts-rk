(** First-order Horn presentation of Hilbert verification. A register in a
    pattern is a clause variable; [variable i] is an object-language variable.
    All arithmetic-theory axioms use the presentation of Ferreira--Ferreira
    (sections 1 and 3). The six common axioms and Q7 have fixed free variables,
    so unrestricted generalization and instantiation supply their instances. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
Import ListNotations.
Unset Implicit Arguments.

Inductive pattern := reg (i:nat) | digit (i:nat) | next (x:pattern)
 | pair (x y:pattern) | tagged (tag:nat) (x:pattern).
Fixpoint tuple xs := match xs with []=>digit 0 | [x]=>x | x::rest=>pair x (tuple rest) end.
Definition node t xs := tagged t (tuple xs).
Definition variable x := tagged 0 x.
Definition z := node 1 [].
Definition s := tagged 2.
Definition plus x y := node 3 [x;y].
Definition times x y := node 4 [x;y].
Definition pred := tagged 5.
Definition eqt x y := node 6 [x;y].
Definition imp x y := node 7 [x;y].
Definition neg := tagged 8.
Definition univ := tagged 9.
Definition disj x y := imp (neg x) y.
Definition conj x y := neg (imp x (neg y)).
Definition equiv x y := conj (imp x y) (imp y x).
Definition exists_ p := neg (univ (neg p)).

Definition tm := tagged 10.
Definition fm := tagged 11.
Definition lift k x y := node 12 [k;x;y].
Definition sub k u x y := node 13 [k;u;x;y].
Definition thm := tagged 14.
Definition x:=reg 0. Definition y:=reg 1. Definition u:=reg 2.
Definition v:=reg 3. Definition w:=reg 4. Definition t:=reg 5.
Inductive test := less (a b:pattern) | at_most (a b:pattern).
Record clause := Rule { slots:nat; tests:list test; premises:list pattern; head:pattern }.
Definition rule n := Rule n [].

Definition unary op input output := [
 rule 1 [input x] (output(op x));
 rule 3 [lift x y u] (lift x (op y) (op u));
 rule 4 [sub x y u v] (sub x y (op u) (op v)) ].
Definition binary op input output := [
 rule 2 [input x;input y] (output(op x y));
 rule 5 [lift x y u;lift x v w] (lift x (op y v) (op u w));
 rule 6 [sub x y u v;sub x y w t] (sub x y (op u w) (op v t)) ].
Definition syntax_rules := [
 rule 1 [] (tm(variable x)); rule 0 [] (tm z);
 rule 1 [] (lift x z z); rule 2 [] (sub x y z z);
 Rule 2 [less y x] [] (lift x (variable y) (variable y));
 Rule 2 [at_most x y] [] (lift x (variable y) (variable(next y)));
 Rule 3 [less u x] [] (sub x y (variable u) (variable u));
 rule 2 [] (sub x y (variable x) y);
 Rule 3 [at_most x u] [] (sub x y (variable(next u)) (variable u));
 rule 1 [fm x] (fm(univ x));
 rule 3 [lift (next x) y u] (lift x (univ y) (univ u));
 rule 5 [lift (digit 0) y u;sub (next x) u v w] (sub x y (univ v) (univ w)) ]
 ++ unary s tm tm ++ binary plus tm tm ++ binary times tm tm
 ++ binary eqt tm fm ++ binary imp fm fm ++ unary neg fm fm.

(** Three redundant classical propositional schemata are written out, so the
    predecessor certificate can use short MP lines. Their Boolean validity
    is checked independently below. *)
Definition and_cases f d h j := imp (equiv f (disj d (conj h j)))
  (imp f (imp (neg h) d)).
Definition transpose a d := imp (imp a (neg d)) (imp d (neg a)).
Definition compose p q r := imp (imp p q) (imp (imp q r) (imp p r)).
Definition logic := [
 rule 2 [fm x;fm y] (thm(imp x (imp y x)));
 rule 3 [fm x;fm y;fm u] (thm(imp (imp x (imp y u)) (imp (imp x y) (imp x u))));
 rule 2 [fm x;fm y] (thm(imp (imp (neg x) (neg y)) (imp y x)));
 rule 2 [fm x;fm y] (thm(imp (univ(imp x y)) (imp (univ x) (univ y))));
 rule 2 [fm x;lift (digit 0) x y] (thm(imp x (univ y)));
 rule 3 [fm x;tm y;sub (digit 0) y x u] (thm(imp (univ x) u));
 rule 1 [tm x] (thm(eqt x x));
 rule 3 [tm x;tm y;tm u] (thm(imp (eqt x y) (imp (eqt x u) (eqt y u))));
 rule 2 [tm x;tm y] (thm(imp (eqt x y) (eqt (s x) (s y))));
 rule 4 [fm x;fm y;fm u;fm v] (thm(and_cases x y u v));
 rule 2 [fm x;fm y] (thm(transpose x y));
 rule 3 [fm x;fm y;fm u] (thm(compose x y u));
 rule 2 [thm(imp x y);thm x] (thm y);
 rule 1 [thm x] (thm(univ x)) ].
Definition congruence op := rule 4 [tm x;tm y;tm u;tm v]
 (thm(imp (eqt x y) (imp (eqt u v) (eqt (op x u) (op y v))))).
Definition free i:=variable (digit i).
Definition common_axioms := map (fun p=>rule 0 [] (thm p))
 [neg (eqt (s(free 0)) z);
  imp (eqt (s(free 0)) (s(free 1))) (eqt (free 0) (free 1));
  eqt (plus (free 0) z) (free 0);
  eqt (plus (free 0) (s(free 1))) (s(plus (free 0) (free 1)));
  eqt (times (free 0) z) z;
  eqt (times (free 0) (s(free 1))) (plus (times (free 0) (free 1)) (free 0))].
Definition q7_body:=eqt (s(free 0)) (free 1).
Definition q7:=imp (neg(eqt (free 0) z)) (exists_ q7_body).
Definition qp7 a b:=equiv (eqt (pred a) b)
   (disj (eqt (s b) a) (conj (eqt a z) (eqt b z))).
Definition common:=syntax_rules ++ logic ++ [congruence plus;congruence times] ++ common_axioms.
Definition source:=common ++ [rule 0 [] (thm q7)].
Definition target:=common ++ unary pred tm tm ++ [
 rule 2 [tm x;tm y] (thm(imp (eqt x y) (eqt (pred x) (pred y))));
 rule 2 [tm x;tm y] (thm(qp7 x y)) ].
Definition contradiction:=thm(eqt z (s z)).

Fixpoint instance (args:nat->pattern) p :=
 match p with reg i=>args i | digit i=>digit i | next a=>next(instance args a)
 | pair a b=>pair (instance args a) (instance args b)
 | tagged i a=>tagged i (instance args a) end.
Definition fill xs := instance (fun i=>nth i xs (digit 0)).
Definition checks t := match t with less a b|at_most a b=>(a,b) end.
Fixpoint in_scope n p := match p with reg i=>(i<?n) |digit _=>true
 |next x|tagged _ x=>in_scope n x |pair x y=>in_scope n x && in_scope n y end.
Definition scoped_rule c := let ok:=in_scope (slots c) in
 ok (head c) && forallb ok (premises c) &&
 forallb (fun g=>let '(a,b):=checks g in ok a && ok b) (tests c).
Example scope : forallb scoped_rule source && forallb scoped_rule target = true.
Proof. reflexivity. Qed.

Theorem redundant_schemata (a d h j p q r:Prop) (classic:forall A:Prop,~~A->A) :
 ((a <-> d \/ (h /\ j)) -> a -> ~h -> d) /\
 ((a -> ~d) -> d -> ~a) /\ ((p->q)->(q->r)->p->r).
Proof. tauto. Qed.
Print Assumptions scope.
Print Assumptions redundant_schemata.
