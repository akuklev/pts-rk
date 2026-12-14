(** Compare the actual PTS classifiers by product inversion and Church–Rosser. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction DefEq Inversions Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectRCheck.
From Interpretation_of_R.functional Require DirectRCodes DirectRFirstOrder DirectRFoundations.
From ClassifierTest Require Observation Admission.
Import CommonCodes Core.
Module D := Observation.D.
Module R := DirectRCodes.Codes.
Module FO := DirectRFirstOrder.FirstOrder.

Local Lemma head_clash {n} (t a : Term nat n) (b : Term nat (S n))
    (stuck : forall u, ~ step nat n t u)
    (distinct : forall c d, t <> Π c d) : ~ def_equiv nat n t (Π a b).
Proof.
  intros eqv. apply def_equiv_prop in eqv as [v [lhs rhs]].
  apply rtc_Π_repr in rhs as [c [d ->]].
  assert (unchanged : forall v, reduces_to nat n t v -> t = v).
  { intros v red. inversion red; subst; [reflexivity|exfalso; eapply stuck; eassumption]. }
  exact (distinct c d (unchanged _ lhs)).
Qed.

Theorem carriers_apart : ~ def_equiv nat 0 D.domain R.Domain.
Proof.
  intro h.
  do 4 (apply equiv_Π_inversion in h as [_ h]).
  revert h. apply head_clash; [intros u step; inversion step|intros c d; discriminate].
Qed.

Local Notation guarded_all := Admission.at_all.

Theorem universal_classifiers_apart body (f : FO.formula 1) :
  ~ def_equiv nat 0 (guarded_all body) (FO.sentence_translation (FO.universal f)).
Proof.
  intro h. apply equiv_Π_inversion in h as [domains _]. exact (carriers_apart domains).
Qed.

Theorem universal_witness_separation body (f : FO.formula 1) p :
  Typed ε p (guarded_all body) -> ~ Typed ε p (FO.sentence_translation (FO.universal f)).
Proof.
  intros wf direct. apply (universal_classifiers_apart body f).
  eapply uniqueness_of_typing; eassumption.
Qed.

(** Rank uniqueness distinguishes the inhabited classifiers themselves even
    when both source atoms are true, independently of all four operands. *)
Theorem equality_classifiers_apart l r s t
    (hl : Typed ε l D.domain) (hr : Typed ε r D.domain)
    (hs : Typed ε s R.Domain) (ht : Typed ε t R.Domain) :
  ~ def_equiv nat 0 (app (app Observation.equality l) r) (R.EqAt s t).
Proof.
  pose proof (Structural.arrow_application _ _ _ _ _ Observation.equality_formation hl) as left.
  pose proof (Structural.arrow_application _ _ _ _ _ left hr) as left_rank.
  pose proof (Structural.arrow_application _ _ _ _ _ DirectRFoundations.Foundations.equality_formation hs) as right.
  pose proof (Structural.arrow_application _ _ _ _ _ right ht) as right_rank.
  intro eqv.
  change (def_equiv nat 0 (app (app Observation.equality l) r)
    (app (app R.Equality s) t)) in eqv.
  assert (ranks : def_equiv nat 0 (𝓤 7) (𝓤 6)).
  { eapply type_stability; [exact left_rank|exact right_rank|constructor|exact eqv]. }
  apply equiv_𝓤_inversion in ranks. discriminate.
Qed.

(** The two independently specified images of numeral equality. *)
Definition old_zero_equality := Observation.atom Observation.equality
  (Admission.numeral_tree 0) (Admission.numeral_tree 0).
Definition direct_zero_equality := FO.sentence_translation (FO.equal FO.zero FO.zero).

Corollary zero_classifiers_apart : ~ def_equiv nat 0 old_zero_equality direct_zero_equality.
Proof.
  apply equality_classifiers_apart; first
    [apply Observation.present_typed | exact DirectRFoundations.Foundations.zero_typed].
Qed.

(** Both ground atoms have witnesses. These two explicit constant functions
    express mutual implication for this one sentence. *)
Definition old_zero_proof := app (app Admission.reflexive (Admission.numeral 0))
  (D.admission (Observation.multiset (Admission.numeral_tree 0))).
Definition direct_zero_proof := DirectRFoundations.Foundations.eR R.zero R.g_zero_proof.

Theorem old_zero_typed : Typed ε old_zero_proof old_zero_equality.
Proof. RkCheck.certify_with 256. Qed.

Theorem direct_zero_typed : Typed ε direct_zero_proof direct_zero_equality.
Proof.
  exact (DirectRFoundations.Foundations.equality_reflexivity_application _ _
    DirectRFoundations.Foundations.zero_typed DirectRFoundations.Foundations.observed_zero_typed).
Qed.

Theorem zero_implications :
  Typed ε (lam direct_zero_equality (shift old_zero_proof))
    (Arrow direct_zero_equality old_zero_equality) /\
  Typed ε (lam old_zero_equality (shift direct_zero_proof))
    (Arrow old_zero_equality direct_zero_equality).
Proof.
  assert (old : Typed ε old_zero_equality (𝓤 7)) by RkCheck.certify_with 256.
  assert (direct : Typed ε direct_zero_equality (𝓤 6)) by RkCheck.certify_with 256.
  split.
  - eapply tLam; [exact direct|apply weakening, old_zero_typed].
  - eapply tLam; [exact old|apply weakening, direct_zero_typed].
Qed.

Print Assumptions carriers_apart.
Print Assumptions universal_classifiers_apart.
Print Assumptions universal_witness_separation.
Print Assumptions equality_classifiers_apart.
Print Assumptions zero_classifiers_apart.
Print Assumptions zero_implications.
