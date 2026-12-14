From Stdlib Require Import Lists.List Logic.ConstructiveEpsilon.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerCoverage ArithmeticProgramTrace
 ArithmeticCheckerCoverageBase ArithmeticCheckerMeaning ArithmeticHornProofs.
From CutTransform Require Import OriginalCut CheckedCut Ground Returns ReturnsEq.
Module NumeralCut.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition query:=invoke Tree [Var 0;Var 1].
Definition matrix:=ArithmeticProgramTrace.predicate_trace ArithmeticCheckerRules.program query.
Definition input c j i:=match i with 0=>encode c|1=>encode (K.encode_judgment j)|_=>0 end.
Definition assertion c j:=Ex (subst_formula (lift_subst (Ground.valuation (input c j))) (embed matrix)).
Definition trace_witness c j (h:accepts c j):{w | holds (extend w (input c j)) (embed matrix)}.
Proof.
 apply constructive_indefinite_ground_description_nat;[intro w;apply Ground.decision|].
 apply (proj2 (ArithmeticProgramTrace.predicate_trace_exact _ query _)).
 unfold query;rewrite invoke_value.
 pose proof (ArithmeticCheckerCoverage.tree_coverage (code_size c) c (proj2 h)) as s.
 unfold ArithmeticCheckerCoverageBase.computes in s;rewrite (proj1 h) in s;exact s.
Defined.
Definition ground_tree c j (h:accepts c j):derives [] (assertion c j).
Proof.
 destruct (trace_witness c j h) as [w ok]. apply (ex_intro _ _ (numeral w)).
 rewrite Ground.at_number;apply (fst (Ground.realize matrix _));exact ok.
Defined.
Definition beta_tree k:=ground_tree _ _ (actual_beta k).
Definition typing_tree k:=ground_tree _ _ (regenerated k).
End NumeralCut.
Print Assumptions NumeralCut.ground_tree.
Print Assumptions NumeralCut.beta_tree.
Print Assumptions NumeralCut.typing_tree.
