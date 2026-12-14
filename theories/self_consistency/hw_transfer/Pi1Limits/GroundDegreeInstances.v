(** Specialization of a fixed closed R proof. Interpret the template once.
    At each numeral the original term applies the head to the numeral and
    its canonical Good witness. No search is performed at an instance. *)
From Stdlib Require Import Arith.PeanoNat Lists.List.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.NormalizationComplexity Require Import RedexRanks AutomaticBound.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic DirectRCheck.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations
 DirectRFirstOrder DirectRFunctionalSyntax DirectRFunctionalTranslation
 DirectRFunctionalSourceAxioms DirectRTheorem7.
From Pi1Limits Require Import GroundDegree GroundDegreeSearch GroundDegreeDiagram GroundDegreeStock GroundDegreeArithmetic.
Import ListNotations Codes Foundations FirstOrder.
Unset Implicit Arguments.

Lemma numeral_degree k : bounded ε (Codes.numeral k) 4.
Proof.
 assert (atoms : forall t, In t [Codes.zero;Codes.successor] -> check_atom 256 t 4 = true).
 { intros t [<-|[<-|[]]]; vm_compute; reflexivity. }
 assert (expr : applications [Codes.zero;Codes.successor] (Codes.numeral k)).
 { induction k; cbn [Codes.numeral]; [apply constant; now left|].
   apply apply_two; [apply constant; right; now left|exact IHk]. }
 exact (application_bound _ _ _ atoms _ expr _ (numeral_typed k)).
Qed.

Lemma positive_numeral_redex k : RedexRank ε (Codes.numeral (S k)) 4.
Proof.
 eapply rr_beta; [exact successor_typed|].
 exact (NegativeLogic.arrow_formation ε Domain Domain 3 3 domain_formation domain_formation).
Qed.

Lemma refuter_redex k : RedexRank ε (refuter k) 14.
Proof.
 apply rr_app_left, rr_app_left. eapply rr_beta; [exact reject_at_typed|].
 change (Typed ε reject_type (𝓤 14)). RkCheck.certify_with 256.
Qed.

Inductive instances : formula 0 -> list nat -> formula 0 -> Prop :=
| no_arguments A : instances A [] A
| next_argument A k ks B :
  instances (FunctionalSyntax.instantiate A (FunctionalSyntax.numeral k)) ks B ->
  instances (universal A) (k::ks) B.

Definition specialize (head:closed_term) (args:list nat) :=
 fold_left (@feed 0) args head.

Lemma one_instance A k f :
 Typed ε f (sentence_translation (universal A)) ->
 Typed ε (feed f k) (sentence_translation (FunctionalSyntax.instantiate A (FunctionalSyntax.numeral k))).
Proof.
 intro H; unfold sentence_translation, FunctionalSyntax.instantiate.
 rewrite FunctionalTranslation.formula_source_subst.
 pose proof (feed_typed ε _ _ _ k H) as typed.
 eapply eq_rect; [exact typed|].
 apply FunctionalTranslation.formula_ext; intro i; dependent elimination i.
 - cbn [fin_match]. symmetry. apply FunctionalSourceAxioms.numeral_translation.
 - match goal with j : Fin 0 |- _ => inversion j end.
Qed.

Lemma specialize_typed A xs B (inst:instances A xs B) : forall f c,
 Typed ε f (sentence_translation A) -> bounded ε f c -> 14<=c ->
 Typed ε (specialize f xs) (sentence_translation B) /\ bounded ε (specialize f xs) c.
Proof.
 induction inst; intros f c typed safe room; [now split|].
 apply IHinst; [apply one_instance,typed| |exact room].
 exact (feed_bound ε f k _ c wf_empty room (one_instance _ _ _ typed) safe).
Qed.

Theorem closed_template A (proof:FunctionalSyntax.derives [] A) :
 let head := proj1_sig (DirectRTheorem7.Theorem7.effective_deduction A proof) in
 let price := Nat.max 14 (conservativeRank head) in
 forall xs B, instances A xs B ->
 Typed ε (specialize head xs) (sentence_translation B) /\ bounded ε (specialize head xs) price.
Proof.
 cbv zeta; intros xs B H. apply (specialize_typed _ _ _ H); [apply proj2_sig| |apply Nat.le_max_l].
 destruct (fixed_bound _ _ (proj2_sig (DirectRTheorem7.Theorem7.effective_deduction A proof))) as [root inner].
 split; [intros r hr; eapply Nat.le_trans; [apply root; exact hr|apply Nat.le_max_r]|
  eapply GroundDegreeContext.relax; [apply Nat.le_max_r|exact inner]].
Qed.

Print Assumptions numeral_degree.
Print Assumptions positive_numeral_redex.
Print Assumptions refuter_redex.
Print Assumptions closed_template.
