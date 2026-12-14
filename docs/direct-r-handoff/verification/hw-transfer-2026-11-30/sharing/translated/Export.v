From Corelib Require Import Extraction ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlNatInt.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticCheckerArithmetization.
From PTSHw Require HWFormulaCodec.
From Translated Require Target.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Extraction Language OCaml.
Extract Inductive predicate => "Dag.atom"
 [ "Dag.Eq" "Dag.Le" "Dag.Zero" "Dag.Succ" "Dag.Add" "Dag.Mul" "Dag.Exp" ].
Extract Inductive pformula => "Dag.t"
 [ "Dag.atom" "Dag.bot" "Dag.imp" "Dag.conj" "Dag.disj" "Dag.all" "Dag.ex" ] "Dag.case".
Extraction "input.ml" ArithmeticCheckerArithmetization.ArithmeticCheckerArithmetization.A.
Extract Inductive HWFormulaCodec.EA.predicate => "Dag.atom"
 [ "Dag.Eq" "Dag.Le" "Dag.Zero" "Dag.Succ" "Dag.Add" "Dag.Mul" "Dag.Exp" ].
Extract Inductive HWFormulaCodec.EA.pformula => "Dag.t"
 [ "Dag.atom" "Dag.bot" "Dag.imp" "Dag.conj" "Dag.disj" "Dag.all" "Dag.ex" ] "Dag.case".
Extraction "fold.ml" Target.sentence.
