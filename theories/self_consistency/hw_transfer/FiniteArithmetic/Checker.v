(** Separate the two finite data used by the H/R witness: the accepted H
    certificate fixes its classifier, and a table at max(p,w) suffices to
    read this particular countertrace. *)
From Stdlib Require Import Arith.PeanoNat Lists.List NArith.NArith Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Hw Require Theories Syntax EAInterpretation.
From Interpretation_of_R Require DirectRCommonCodes DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From FiniteReflection Require Trace Diagram Reading Inference Specialize.
From PTSHw Require HWFormulaC.
From CutTransfer Require Ground.
From FiniteArithmetic Require GraphTable Boundary Quantifiers.
Import FirstOrder FunctionalSyntax ListNotations.
Local Open Scope nat_scope.
Unset Implicit Arguments.
Local Opaque HWFormulaC.encoded_A.

Theorem falsifies p w (accept:Trace.accepts p w) (graphs:GraphTable.test(Nat.max p w)=true) :
 ~Diagram.T.den (Nat.max p w) 0 Trace.target.
Proof.
 pose(xs:=[w;p]);pose(q:=Hw.Syntax.Not HWFormulaC.encoded_A).
 assert(level:Ground.largest xs+0=Nat.max p w)by(unfold xs;cbn [Ground.largest fold_right];lia).
 change (~Diagram.T.den (Nat.max p w) 0 (FullNATInterpretation.full_nat_translation 0 (Ground.sentence xs q))).
 rewrite <-level. apply Quantifiers.from_row.
 - destruct(proj1 (Theories.delta0b_correct _ _) HWFormulaC.encoded_A_delta0) as [wf bounds].
   apply Boundary.checked;[now rewrite level|constructor;exact bounds|exact wf].
 - exact HWFormulaC.encoded_A_scoped.
 - intro neg;apply neg;unfold Ground.assignment.
   apply (proj2 (Trace.same_matrix(fun i=>nth i xs 0))).
   refine(proj1(Trace.E.holds_ext _ _ _ _) accept).
   intros [|[|i]];[reflexivity|reflexivity|destruct i;reflexivity].
Qed.
Definition classifier cert := sentence_translation (Reading.close(Inference.conditions cert) Trace.target).
Definition positive cert (ok:Theories.check_proof Theories.TH cert Trace.target=true) :
 {t:Term nat 0 | @typ nat RankSorts 0 ε t (classifier cert)} :=
 DirectRTheorem7.Theorem7.effective_deduction _ (Inference.theoremhood _ _ ok).
Definition negative cert (ok:Theories.check_proof Theories.TH cert Trace.target=true) p w
 (hit:Trace.accepts p w)(graphs:GraphTable.test(Nat.max p w)=true) :
 {u:Term nat 0 | @typ nat RankSorts 0 ε u (DirectRCommonCodes.CommonCodes.Arrow (classifier cert) DirectRCommonCodes.CommonCodes.Bottom)} :=
 DirectRTheorem7.Theorem7.effective_deduction _ (Specialize.refute (Nat.max p w) _ _
  (proj1(Inference.certified _ _ ok))(falsifies p w hit graphs)).
Theorem application cert ok p w hit graphs :
 @typ nat RankSorts 0 ε (app(proj1_sig(negative cert ok p w hit graphs))(proj1_sig(positive cert ok)))
 DirectRCommonCodes.CommonCodes.Bottom.
Proof. exact(DirectRStructural.Structural.arrow_application _ _ _ _ _
 (proj2_sig(negative cert ok p w hit graphs))(proj2_sig(positive cert ok))). Qed.
Print Assumptions falsifies.
Print Assumptions positive.
Print Assumptions application.
