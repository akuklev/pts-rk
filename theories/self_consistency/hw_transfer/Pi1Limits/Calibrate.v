(** The five equality partitions of three numbers all occur as the
    triple (x+y,x*y,2^x) with x,y at most two.  Extend each
    partial renaming injectively to other labels. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
Unset Implicit Arguments.

Definition coordinates a b c :=
 if a=?b then if b=?c then (2,2) else (0,0)
 else if a=?c then (0,1) else if b=?c then (1,2) else (0,2).

Definition rename a b c i :=
 let '(x,y):=coordinates a b c in
 if i=?a then x+y else if i=?b then x*y else if i=?c then 2^x else 5+i.

Lemma realizes a b c :
 let '(x,y):=coordinates a b c in
 x<=2 /\ y<=2 /\ rename a b c a=x+y /\ rename a b c b=x*y /\ rename a b c c=2^x /\
 forall i j,rename a b c i=rename a b c j <-> i=j.
Proof.
 unfold rename,coordinates.
 repeat match goal with |- context[if ?v then _ else _] =>
   first [has_evar v;fail 1 | destruct v eqn:?] end;
 repeat split;intros;repeat match goal with
 | H:(_ =? _) = true |- _ =>apply Nat.eqb_eq in H
 | H:(_ =? _) = false |- _ =>apply Nat.eqb_neq in H end;
 repeat match goal with |- context[if (?a =? ?b) then _ else _] =>destruct (Nat.eqb_spec a b) end;
 repeat match goal with H:context[if (?a =? ?b) then _ else _] |- _ =>destruct (Nat.eqb_spec a b) end;
 cbn in *;lia.
Qed.
Print Assumptions realizes.
