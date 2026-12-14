From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Typing Context Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes.
From DirectWitness Require Observation.
From DirectWindow Require Window Ladder Observer Use Controls.
From DirectWindowPass Require Pass.
From DirectWindowSource Require Witness.
Require DirectWindowSource.Export DirectWindow.Query DirectWindow.Frontier.
Import DirectRCommonCodes.CommonCodes.
Definition formation : @typ nat RankSorts 0 ε Witness.K (𝓤 3) := Witness.formed.
Definition original : @typ nat RankSorts 0 ε Witness.t Witness.K := Witness.typed.
Definition applied : forall (em:forall P:Prop,or P (~P)) (p w:nat)
 (row:Observation.accepts Observation.Published.A p w=true),
 @typ nat RankSorts 0 ε (app(Witness.u em p w row)Witness.t) Bottom := Witness.application.
Definition negative : forall (em:forall P:Prop,or P (~P)) (p w:nat)
 (row:Observation.accepts Observation.Published.A p w=true),
 @typ nat RankSorts 0 ε (Witness.u em p w row)(Arrow Witness.K Bottom) := Witness.refuter.
Definition arbitrary_diagram := @Use.specialize.
Definition cyclic_test := Controls.typed.
Definition wrong_witness := Controls.mismatched.
Definition course := Pass.selected.
Print Assumptions formation.
Print Assumptions original.
Print Assumptions applied.
Print Assumptions negative.
Print Assumptions arbitrary_diagram.
Print Assumptions cyclic_test.
Print Assumptions wrong_witness.
Print Assumptions course.

Module X := DirectWindowSource.Export.
Definition delivered : @typ nat RankSorts 0 ε X.t X.K := X.typed.
Definition delivered_rank : @typ nat RankSorts 0 ε X.K (𝓤 3) := X.formed.
Definition every_input : forall (em:forall P:Prop,or P (~P)) (p w:nat),
 {z:Term nat 0 | @typ nat RankSorts 0 ε z
   (Arrow X.K (Arrow (DirectWindow.Fold.truth(Observation.accepts Observation.Published.A p w)) Bottom))} := X.at_pair.
Definition same_pair : forall (em:forall P:Prop,or P (~P)) (p w:nat)
 (row:Observation.accepts Observation.Published.A p w=true),
 @typ nat RankSorts 0 ε (app(X.u em p w row)X.t) Bottom := X.application.
Definition actual_identity := X.genuine.
Definition arbitrary_rows := DirectWindow.Frontier.admission.
Definition source_profile := X.identifies.
Print Assumptions delivered.
Print Assumptions delivered_rank.
Print Assumptions every_input.
Print Assumptions same_pair.
Print Assumptions actual_identity.
Print Assumptions arbitrary_rows.
Print Assumptions source_profile.

Definition raw_attacker := @DirectWindow.Public.run_attack.
Definition shared_ranges := X.readable.
Lemma wrong_trace names rules L :
 DirectWindow.Public.run_attack DirectWindow.Query.proof_query names rules Observation.identity_code 0 L=None.
Proof.
 unfold DirectWindow.Public.run_attack;destruct (Bool.bool_dec _ true) as [accepted|];[|reflexivity].
 exfalso;change(Observation.accepts Observation.Published.ProofTrace Observation.identity_code 0=true) in accepted.
 rewrite Observation.mismatched in accepted;discriminate.
Qed.
Lemma unnamed_root rules p w L : DirectWindow.Public.run DirectWindow.Query.bottom_query nil rules p w L=None.
Proof. reflexivity. Qed.
Print Assumptions raw_attacker.
Print Assumptions shared_ranges.
Print Assumptions wrong_trace.
Print Assumptions unnamed_root.
