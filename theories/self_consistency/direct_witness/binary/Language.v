(** Compact arithmetic syntax for the finite binary proof checker.
    Pair is an abbreviation for its original arithmetic expression. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
 ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerProgram.
Import ListNotations.
Module E := ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Module T := ArithmeticTreeCodes.ArithmeticTreeCodes.
Module H := ArithmeticHornProofs.ArithmeticHornProofs.
Module Op := ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Inductive expr := Var (i:nat) | numeral (n:nat) | Succ (x:expr)
 | Add (x y:expr) | Mul (x y:expr) | Exp (x:expr) | pair_term (x y:expr).
Definition Zero := numeral 0.
Fixpoint expand x := match x with
 | Var i=>E.Var i | numeral n=>T.numeral n | Succ t=>E.Succ (expand t)
 | Add s t=>E.Add (expand s) (expand t) | Mul s t=>E.Mul (expand s) (expand t)
 | Exp t=>E.Exp (expand t) | pair_term s t=>T.pair_term (expand s) (expand t) end.
Inductive guard := Equal (x y:expr) | LessEq (x y:expr).
Definition test g := match g with
 | Equal x y=>H.Equal (expand x) (expand y) | LessEq x y=>H.LessEq (expand x) (expand y) end.
Record clause := Clause { head:expr; premises:list expr; guards:list guard }.
Definition unpack c := H.Build_clause (expand (head c)) (map expand (premises c)) (map test (guards c)).
Fixpoint tuple_term xs := match xs with []=>Zero | x::rest=>pair_term x (tuple_term rest) end.
Definition invoke op xs := pair_term (numeral (Op.opcode_number op)) (tuple_term xs).
Fixpoint literal(c:code) := match c with StructuralCodes.Atom t=>numeral (T.tag_number t)
 | Pair a b=>pair_term (literal a) (literal b) end.
Definition atom t := numeral (T.tag_number t).
Definition unary t x := pair_term (atom t) x.
Definition binary t x y := unary t (pair_term x y).
Fixpoint codes xs := match xs with []=>atom GEmpty | x::rest=>pair_term x (codes rest) end.
Definition nc n := literal (encode_nat n).
Definition cj n G := unary GEmpty (pair_term n G).
Definition tj n G t A := unary CVar (pair_term n (pair_term G (pair_term t A))).
Definition ej n G t u A := unary ERefl (pair_term n (pair_term G (pair_term t (pair_term u A)))).
Definition make op args body tests := Clause (invoke op args) body tests.

Lemma invoke_expands op xs : expand (invoke op xs)=Op.invoke op (map expand xs).
Proof. unfold invoke,Op.invoke;cbn [expand]; f_equal; induction xs;cbn;congruence. Qed.
Print Assumptions invoke_expands.
