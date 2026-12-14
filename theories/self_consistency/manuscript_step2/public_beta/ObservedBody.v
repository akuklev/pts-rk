(** Rebuild both original substitutions in the narrow cut allocator, even
    when their observed outputs come from two unrelated checker tables. *)
From SubstitutionBinders Require Import Ops.
From NormalEntry Require Import Schema.
From SelectedOriginal Require Import Fields Forest Immediate.
From TreePilot Require Complete.
From RetainedCut Require Cut Observed.
From LocalLookup Require LeanReturn.
From PTSrk.SelfConsistency Require Import ArithmeticExistingRawSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn := rename_term.

Theorem both G F z H P K L Y Z
 (src : derives G (model (original_size F) (original_rows F) (Succ (original_size F))))
 (proj : derives G (Projected.model (original_size F) (original_rows F) (judgments F)))
 (packet : derives G (Fields.packet F z))
 (hm : derives G (model H P (Succ H))) (km : derives G (model K L (Succ K)))
 (body : derives G (subs P H (z 7) (z 6) Y))
 (family : derives G (subs L K (z 7) (z 5) Z)) :
 derives G (LeanReturn.output (size (original_size F)) (z 0) (z 1) Y Z (z 9)).
Proof.
 eapply (Cut.checkers G (original_size F)). intros J f R T move mid big.
 rewrite LeanReturn.output_ren, size_ren.
 set (env := action (rn f) F). set (v := acted f z).
 pose proof (move _ src) as sm. rewrite model_rename in sm.
 pose proof (move _ proj) as pm. rewrite Complete.projected_ren in pm.
 pose proof (move _ packet) as pk. rewrite Fields.packet_ren in pk.
 pose proof (move _ hm) as mb. rewrite model_rename in mb.
 pose proof (move _ km) as mf. rewrite model_rename in mf.
 pose proof (move _ body) as sb. unfold subs in sb. rewrite fact_rename in sb.
 pose proof (move _ family) as sf. unfold subs in sf. rewrite fact_rename in sf.
 pose (guards := carry J (original_size env) (original_rows env)
   (Complete.carrier (original_size env)) R v (Forest.cover _ _) sm mid (and_left _ _ _ pk)).
 pose (b := Immediate.substitution J (original_size env) R T v (v 6) mid big guards ltac:(slot 4 guards)).
 pose (c := Immediate.substitution J (original_size env) R T v (v 5) mid big guards ltac:(slot 3 guards)).
 apply (Cut.both J env v R T (rn f Z) (rn f Y) sm pm pk mid big).
 - exact (Observed.agree _ _ _ _ _ _ _ _ big mf sf c).
 - exact (Observed.agree _ _ _ _ _ _ _ _ big mb sb b).
Qed.
Print Assumptions both.
