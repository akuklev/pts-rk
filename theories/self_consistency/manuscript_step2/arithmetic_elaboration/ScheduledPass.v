(** Compose the checked 814-stride source scheduler with the two degree passes. *)
From ManuscriptArithmeticElaboration Require Import Scheduled PacketPass.
From ManuscriptArithmeticPass Require Import PassInduction.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticBoundedDigitSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Theorem scheduled G p i a y e R H c d D t A b l Z
 (original:ArithmeticSourceTreeInduction.certificate G e)(segment:derives G(PacketSchedule.frame e))
 (tree:derives G(ArithmeticSourcePremiseInduction.source e c(tj d D t A)))
 (binary:derives G(SourceLengths.binary_row(e 0)(e 1)c b l))
 (height:derives G(Le(SourceLengths.index 814(e 6)l)(e 2)))
 (pass_frame:derives G(frame p i a y(e 3)R H))
 (use:forall J f,extends G J f->forall g pf n,derives J(rows(act(rn f)p)(rn f a)(rn f y)(rn f(e 3))(rn f R)(rn f H)
  (rn f c)(rn f d)(rn f D)(rn f t)(rn f A)g pf n)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Scheduled.scheduled G e c d D t A b l Z original segment tree binary height).
 intros J f move q fits saved. pose proof(move _ pass_frame)as fr;rewrite frame_ren in fr.
 eapply(completed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fr fits saved).
 intros K h more g pf n output;rewrite !rename_term_comp in output;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(use K (fun j=>h(f j)) ltac:(intros F D0;pose proof(more _ (move _ D0))as out;now rewrite ArithmeticDomainSyntax.rename_formula_comp in out) g pf n).
 rewrite compose_act in output;exact output.
Qed.
Print Assumptions scheduled.
