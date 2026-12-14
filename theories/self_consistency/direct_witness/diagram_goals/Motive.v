(** Attempt to carry a structural reader for the intermediate row of a
    marked execution. This constraint persists after fixing the program. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing AbstractRewriting Reduction DefEq Inversions Preservation Ranks.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural.
From DirectWitness Require Import Run.
From DirectCounted Require Trace.
From DirectBinder Require Shape Cursor.
Import ListNotations Core CommonCodes Structural.
Lemma generator_sort n (G:Ctx nat n) row (data:Typed G row Run.cell_at) :
 Typed G (Shape.G row) (𝓤 6).
Proof.
 pose proof(lift_closed_typed G _ _ Shape.family_sorted)as H.
 change(Typed G (lift_closed Shape.family)(Arrow Run.cell_at (𝓤 6)))in H.
 exact(arrow_application _ _ _ _ _ H data).
Qed.
Theorem generator_argument n (G:Ctx nat n) row (data:Typed G row Run.cell_at) result level :
 Typed G (Π (Shape.G row) result)(𝓤 level) -> 7<=level.
Proof.
 intro H;destruct(Π_inversion RankSorts _ _ _ H)as [a [b [c [rule [domain [_ eq]]]]]].
 pose proof(uniqueness_of_typing G _ _ _ (generator_sort _ _ _ data) domain)as same.
 apply equiv_𝓤_inversion in same,eq;change(c=Nat.max(S a)b)in rule;lia.
Qed.
Lemma genuine_motive : hd_error Trace.cases=Some(30,nArrow Run.C(NSort 5)).
Proof. reflexivity. Qed.
Theorem readback_blocked n (G:Ctx nat n) motive row result
 (data:Typed G row Run.cell_at)
 (typed:Typed G motive(Arrow Run.cell_at (𝓤 5))) (valid:wf G) :
 ~ RTC (Reduction.step nat n) (app motive row) (Π (Shape.G row) result).
Proof.
 intro step;pose proof(arrow_application _ _ _ _ _ typed data)as start.
 assert (pres:forall t u, RTC(Reduction.step nat n)t u -> Typed G t (𝓤 5) -> Typed G u (𝓤 5)).
 { intros t u path;induction path;intro initial;[exact initial|apply IHpath;eapply subject_reduction;eassumption]. }
 pose proof(pres _ _ step start)as last.
 pose proof(generator_argument n G row data result 5 last);lia.
Qed.
Print Assumptions genuine_motive.
Print Assumptions readback_blocked.
Theorem returns_generator n (G:Ctx nat n) row (data:Typed G row Run.cell_at) :
 ~Typed G (Shape.G row) (𝓤 5).
Proof.
 intro small;pose proof(uniqueness_of_typing G _ _ _ (generator_sort _ _ _ data) small)as eq.
 apply equiv_𝓤_inversion in eq;discriminate.
Qed.
Print Assumptions returns_generator.
