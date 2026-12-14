From Corelib Require Import Extraction.
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlNatInt Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticCheckerRules ArithmeticCheckerProgram ArithmeticProgramTrace.
Import ListNotations.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition input_trace := ArithmeticProgramTrace.trace ArithmeticCheckerRules.program (invoke BottomQuery [Var 0]).
Extract Inductive term => "int"
  ["Dag.var" "Dag.zero" "Dag.succ" "Dag.add" "Dag.mul" "Dag.exp"].
Extract Constant rename_term => "Dag.rename".
Extract Constant ArithmeticClauseFormula.term_bound => "Dag.bound".
Extraction "input.ml" input_trace.
