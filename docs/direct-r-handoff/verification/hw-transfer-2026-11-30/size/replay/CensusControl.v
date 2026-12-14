(** Small literal control for flattening, including shifted free variables,
    both binder kinds, every term constructor, and the false anchor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith.
From Hw Require Import Syntax SyntaxCodec BinaryCodec.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTraceSyntax.
From PTSHw Require HWFormulaCodec HWFormulaC HWFormulaSize.
Module EA := ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Module T := ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Definition fixture :=
  T.TAll 0 (T.TEx (T.TOr T.TFalse (T.TAnd
    (T.TEq (EA.Mul (EA.Var 0) (EA.Add (EA.Succ (EA.Var 2)) (EA.Exp (EA.Var 1)))) EA.Zero)
    (T.TLe (EA.Var 2) (EA.Var 1))))).
Definition phi := All (All (Not (HWFormulaCodec.matrix (T.flatten 0 S fixture) (fun i => i) 0))).
Fixpoint depth t := match t with Atom _ => 0 | Fork a b => S (Nat.max (depth a) (depth b)) end.
Example literal_control :
  (formula_size phi,tree_nodes (enc_formula phi),depth (enc_formula phi),S (length (tree_bits (enc_formula phi)))) =
  (161,459,76,1279).
Proof. vm_compute. reflexivity. Qed.
Example size_anchor : N.of_nat (formula_size HWFormulaC.encoded_C) = 340759120%N := HWFormulaSize.encoded_C_size.
Print Assumptions size_anchor.
Print Assumptions literal_control.
