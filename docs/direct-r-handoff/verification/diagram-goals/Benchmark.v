From Stdlib Require Import Extraction ExtrOcamlBasic ExtrOcamlNatInt Lists.List.
From DirectWindow Require Import Window Replay Sequent Rule Ports Observer.
From DirectDiagramGoals Require Import PrefixSlice Screen.
Import E ListNotations.
Definition physical_table (i:nat) := names [] i (Succ(Var i)) (parent_body Var).
Definition arithmetic_table (i:nat) := names [] i (Succ(Var i)) (Le(Var 0)(Var 1)).
Definition measure table r := read r zero_env(ledger(table 0) wires).
Definition measure_filtered table r := let names:=table 0 in read r zero_env(ledger names(residual names wires)).
Extraction Language OCaml.
Extract Constant plus => "Safe.add".
Extract Constant mult => "Safe.mul".
Extract Constant Corelib.Init.Nat.pow => "Safe.power".
Extract Constant Stdlib.Arith.PeanoNat.Nat.pow => "Safe.power".
Extract Constant Nat.pow => "Safe.power".
Extraction "slice.ml" physical_table arithmetic_table measure measure_filtered.
