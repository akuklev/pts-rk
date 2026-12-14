(** Conversion follows the common forward reduct of the typed endpoints. *)
From Equations Require Import Equations.
From Pi1Limits Require Import FixedDegreeQuoteRanks.
From ManuscriptWeakHead Require Import CheckedEquations.
From ManuscriptSourceDecoration Require SourceEquations.

Lemma one n (t u:Term nat n) (st:t →ᵝ u) :
 forall (G:Ctx nat n) T s, @wf nat RankSorts n G -> ty n G t T -> tagged G t s ->
 exists v, tagged G u v /\ inhabited (conv s v).
Proof.
 induction st;intros G C s wg p dec;dependent elimination dec.
 - destruct (IHst _ _ _ wg t t1) as [v [tag [eqn]]].
   exists (product a b v T0);split.
   + econstructor;[eapply subject_reduction;eassumption|
       eapply typing_context_last_reduction;[exact wg|exact t|apply rtc_in,st|exact t0]|
       exact tag|eapply change_domain;eassumption].
   + constructor;apply SourceEquations.pi_fields;[exact eqn|apply identical].
 - destruct (IHst _ _ _ (wf_cons _ wg t) t0 t2) as [v [tag [eqn]]].
   exists (product a b S0 v);split.
   + econstructor;[exact t|eapply subject_reduction;[exact t0|eapply wf_cons;eassumption|exact st]|assumption..].
   + constructor;apply SourceEquations.pi_fields;[apply identical|exact eqn].
 - destruct (λ_inversion RankSorts _ _ _ p) as [a [B [ann [body prod]]]].
   destruct (IHst _ _ _ wg ann t5) as [v [tag eqn]].
   exists (abstraction v u);split;[constructor;[exact tag|eapply change_domain;eassumption]|constructor;apply identical].
 - destruct (λ_inversion RankSorts _ _ _ p) as [a [B [ann [body prod]]]].
   destruct (IHst _ _ _ (wf_cons _ wg ann) body t6) as [v [tag [eqn]]].
   exists (abstraction S1 v);split;[constructor;assumption|constructor;apply lambda_body,eqn].
 - destruct (app_inversion RankSorts _ _ _ p) as [A [B [op [arg prod]]]].
   destruct (IHst _ _ _ wg op ltac:(eassumption)) as [v [tag [eqn]]].
   exists (application v u0);split;[constructor;assumption|constructor;apply operator,eqn].
 - destruct (app_inversion RankSorts _ _ _ p) as [A [B [op [arg prod]]]].
   destruct (IHst _ _ _ wg arg ltac:(eassumption)) as [v [tag [eqn]]].
   exists (application F v);split;[constructor;assumption|constructor;apply operand,eqn].
 - match goal with d:tagged _ (lam _ _) _ |- _ => dependent elimination d end.
   destruct (app_inversion RankSorts _ _ _ p) as [A [B [op [arg prod]]]].
   destruct (λ_inversion RankSorts _ _ _ op) as [a [T [ann [body det]]]].
   apply equiv_Π_inversion in det as [domains families].
   exists (single u u0);split.
   + eapply beta_sub;[eapply typ_conv;[exact arg|exact ann|exact domains]|exact t9|exact t5].
   + constructor;unfold conv;cbn [erase];rewrite erase_single;apply contract.
Qed.

Lemma forward n (t u:Term nat n) (path:t ↠ᵝ u) :
 forall (G:Ctx nat n) T s, @wf nat RankSorts n G -> ty n G t T -> tagged G t s ->
 exists v, tagged G u v /\ inhabited(conv s v).
Proof.
 induction path;intros G T s wg p tag.
 - exists s;split;[exact tag|constructor;apply identical].
 - destruct (one _ _ _ H G T s wg p tag) as [v [q [l]]].
   destruct (IHpath G T v wg (subject_reduction _ _ _ p wg H) q) as [w [h [r]]].
   exists w;split;[exact h|constructor;exact(compose l r)].
Qed.

Theorem coherent n (G:Ctx nat n) A B a b s t :
 @wf nat RankSorts n G -> ty n G A (𝓤 a) -> ty n G B (𝓤 b) ->
 A =ᵝ B -> tagged G A s -> tagged G B t -> inhabited(conv s t).
Proof.
 intros wg p q eqn sa sb;apply def_equiv_prop in eqn as [z [l r]].
 destruct (forward _ _ _ l G _ s wg p sa) as [v [tv [ev]]].
 destruct (forward _ _ _ r G _ t wg q sb) as [w [tw [ew]]].
 destruct (unique _ _ _ _ tv _ tw);constructor;exact(compose ev(reverse ew)).
Qed.
Print Assumptions coherent.
