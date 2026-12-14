From Corelib Require Import Extraction ExtrOcamlBasic.
From Stdlib Require Import ExtrOcamlNatInt.
From PTSHw Require HWFormulaC HWFormulaCodec.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticCheckerArithmetization.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Extraction Language OCaml.
Extract Inductive predicate => "Dag.atom"
 [ "Dag.Eq" "Dag.Le" "Dag.Zero" "Dag.Succ" "Dag.Add" "Dag.Mul" "Dag.Exp" ].
Extract Inductive pformula => "Dag.t"
 [ "Dag.atom" "Dag.bot" "Dag.imp" "Dag.conj" "Dag.disj" "Dag.all" "Dag.ex" ]
 "Dag.case".
Extraction "input.ml" ArithmeticCheckerArithmetization.ArithmeticCheckerArithmetization.A.
Extract Inductive HWFormulaCodec.EA.predicate => "Dag.atom"
 [ "Dag.Eq" "Dag.Le" "Dag.Zero" "Dag.Succ" "Dag.Add" "Dag.Mul" "Dag.Exp" ].
Extract Inductive HWFormulaCodec.EA.pformula => "Dag.t"
 [ "Dag.atom" "Dag.bot" "Dag.imp" "Dag.conj" "Dag.disj" "Dag.all" "Dag.ex" ]
 "Dag.case".
From Hw Require Syntax.
Extract Inductive Syntax.term => "int"
 [ "(fun i -> i)" "(fun _ -> failwith ""non-variable term"")"
   "(fun _ -> failwith ""non-variable term"")" "(fun _ -> failwith ""non-variable term"")" ]
 "(fun var _ _ _ i -> var i)".
Extract Inductive Syntax.formula => "Render.t"
 [ "Render.eq" "Render.rel1" "Render.rel2" "Render.rel3"
   "Render.imp" "Render.neg" "Render.all" ].
Extraction "reference.ml" HWFormulaCodec.matrix.

(** Extract the literal side independently with plain Hw formula constructors.
    Delaying evaluation at the predicate matrix keeps unrelated module-level
    proof objects out of OCaml initialization. *)
Definition literal_sentence p :=
  Syntax.All (Syntax.All (Syntax.Not (HWFormulaCodec.matrix p (fun i => i) 0))).
Example literal_target : literal_sentence HWFormulaC.CheckArith.A = HWFormulaC.encoded_C.
Proof. reflexivity. Qed.
Extract Inductive Syntax.formula => "Consistency_target_sharing.formula"
 [ "Literal.eq" "Literal.rel1" "Literal.rel2" "Literal.rel3"
   "Consistency_target_sharing.Imp" "Consistency_target_sharing.Not" "Consistency_target_sharing.All" ].
Extraction "expected.ml" literal_sentence.
