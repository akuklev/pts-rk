(** Install the annotated beta leaf once in the common receiver. Its entire
    rewritten SContract fits the base of the signed certificate envelope. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticRawSubstitutionCarrier ArithmeticTermTowerBounds.
From ManuscriptPassSignedWalk Require Import Frame Composition.
From ManuscriptPassSignedCut Require Import PaidStep ContextParent EndpointScopes.
From ManuscriptPassOutputs Require CutBeta.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptProbeDepth Require ScopeNodes.
From ManuscriptArithmeticPass Require Workspace.
From AgreementIntegration Require AgreementApplicationBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Local Abbreviation red:=SignedRows.redex.
Local Abbreviation rn:=rename_term.
Local Ltac get h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in get t].
Lemma original_fact G e op xs (m:derives G (services e)) (d:derives G (fact (e 4) (Succ (e 3)) op xs)) :
 derives G (fact (e 20) (Succ (e 19)) op xs).
Proof.
 pose (machine:=and_left _ _ _ m).
 pose (frame:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ m))).
 unfold ScopeNodes.frame in frame.
 apply (ArithmeticRawSubstitutionCarrier.original_fact _ (params e) _ _ machine).
 eapply ArithmeticModelCarrier.original_fact;[get frame|get frame|exact (source_model _ _ machine)|exact d].
Qed.
Theorem beta G e n k d z A b u t x y (m:derives G (services e))
 (v:derives G (Frame.input e false n (SignedRows.contraction A b u) (red A b u) t))
 (old:derives G (fact (e 4) (Succ(e 3)) Substitute [Zero;u;b;t]))
 (l:derives G (live e n k d z)) (cuts:derives G (substitutions e k z (red A b u) t x y)):
 derives G (Frame.answer e false n (SignedRows.contraction A b u) x y).
Proof.
 pose (machine:=and_left _ _ _ m).
 pose (src:=ArithmeticRawSubstitutionCarrier.original_fact _ (params e) _ _ machine
   (and_left _ _ _ (Frame.original_scopes G e false n (SignedRows.contraction A b u) (red A b u) t m v))).
 pose (op:=ArithmeticModelCarrier.original_fact _ _ _ _ _ Scope _ (ArithmeticRawSubstitutionCarrier.scope_to_target _ _ machine)
   (scope_model _ _ machine) (target_model _ _ machine) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ l)))).
 assert (raw:derives G (model(e 5)(e 6)(Succ(e 5)))) by (unfold services in m;get m).
 assert (rw:derives G (Le (ArithmeticTermTowerBounds.iterate 153 (e 19)) (e 5))) by (unfold services in m;get m).
 assert (bw:derives G (Le (Workspace.price (e 19)) (e 0))) by (unfold services in m;get m).
 pose (tv:=transitive _ _ _ _ bw (transitive _ _ _ _ (ContextParent.base_le G (e 0)(e 9))
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _) (Composition.room _ _ m)))).
 pose (edge:=CutBeta.root G (e 19) (e 20) (e 5) (e 6) (e 7) (e 8) n k z A b u t x y (target_model _ _ machine) raw
   (Composition.receiver _ _ m) (and_left _ _ _ l) op src (original_fact G e Substitute [Zero;u;b;t] m old)
   (and_left _ _ _ cuts) (and_right _ _ _ cuts) rw tv).
 eapply ex_elim;[exact edge|].
 match goal with |-derives (?F::?I) _=>pose (mv:=ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.under_binder G F);
   pose (small:=and_left _ _ _ (here I F));pose (row:=and_right _ _ _ (here I F)) end.
 unfold shift_formula;rewrite answer_ren.
 apply (PaidStep.put _ _ _ _ _ _ _ _ _ (Var 0));[apply AgreementApplicationBudget.base_fund;
   exact (transitive _ _ _ _ small (mv _ bw))|exact row].
Qed.
Print Assumptions beta.
