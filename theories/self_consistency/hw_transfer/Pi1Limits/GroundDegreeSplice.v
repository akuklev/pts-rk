(** Keep the numeral/Good applications and the outer refutation literal.
    Only the independently produced guard and denial proofs are normalized.
    Their classifiers are ground instances of two fixed formula shapes. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import RedexRanks Greedy Safety AutomaticBound.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRLogic.
From Interpretation_of_R.functional Require Import DirectRCodes DirectRFoundations DirectRFirstOrder
 DirectRFunctionalSyntax.
From FiniteReflection Require Diagram Specialize.
From CutTransfer Require Prefix.
From Pi1Limits Require Import GroundDegree GroundDegreeArithmetic GroundDegreeCases GroundDegreeContext
 GroundDegreeDiagram GroundDegreeSearch GroundDegreeNormal GroundDegreeMarks.
Import DirectRKernel.Core Codes Foundations FirstOrder.
Unset Implicit Arguments.

Definition paid {n} (G:Ctx nat n) t d := ranks G t d /\ live G t d /\ RankSafe G t d.

Inductive expression {n} (G:Ctx nat n) d : Term nat n -> Prop :=
| leaf t : paid G t d -> expression G d t
| combine f u : expression G d f -> expression G d u -> expression G d (app f u).

Lemma price {n} (G:Ctx nat n) d t (expr:expression G d t) T :
 @wf nat RankSorts n G -> Typed G t T -> paid G t d.
Proof.
 intros wfG; revert T. induction expr; intros T typed; [exact H|].
 destruct (app_inversion RankSorts _ _ _ typed) as (A & B & fn & arg & eq).
 destruct (IHexpr1 _ fn) as [head [fl fs]]. destruct (IHexpr2 _ arg) as [_ [ul us]].
 split.
 - intros r hr; destruct (typing_type_rank _ _ _ wfG fn) as [s hs].
   exact (Nat.le_trans _ _ _ (application_rank_le_function G f u r s wfG hr hs) (head s hs)).
 - split; [exact (conj head (conj fl ul))|exact (conj fs (conj us (fun _=>head)))].
Qed.

Lemma normal_ren {n} (t:Term nat n) : forall m (f:Fin n->Fin m),
 normalb (rename f t) = normalb t.
Proof. induction t; intros; cbn [rename normalb]; rewrite ?IHt1, ?IHt2, ?isLambda_rename; reflexivity. Qed.

Lemma lift_normal {n} (G:Ctx nat n) f T s d :
 @wf nat RankSorts n G -> environment G d -> Typed ε f T -> Typed ε T (𝓤 s) ->
 normalb f=true -> s<=d -> expression G d (lift_closed f).
Proof.
 intros wfG env term formed normal room; apply leaf.
 pose proof (lift_closed_typed G _ _ term) as typed.
 pose proof (lift_closed_typed G _ _ formed) as formG.
 assert (hn:normalb (@lift_closed n f)=true) by (unfold lift_closed; now rewrite normal_ren).
 split.
 - intros r hr. pose proof (type_rank_unique G _ r s wfG hr (ex_intro _ _ (conj typed formG))). lia.
 - split; [eapply normal_labels; eassumption|].
   eapply bound_to_safe; [exact wfG|exact typed|intros r hr; rewrite (normal_no_redex _ _ _ hr) in hn; discriminate].
Qed.

Lemma lift_small {n} (G:Ctx nat n) f T d :
 @wf nat RankSorts n G -> 14<=d -> Typed ε f T -> bounded ε f 14 ->
 expression G d (lift_closed f).
Proof.
 intros wfG room term [root inner]; apply leaf.
 assert (under:inside G (lift_closed f) d) by (eapply lifted; [exact wfG|exact term|eapply relax; eassumption]).
 split.
 - intros r hr. destruct (typing_type_rank _ _ _ wf_empty term) as (s & U & typed & formed).
   assert (rs:r=s) by (eapply type_rank_unique; [exact wfG|exact hr|
     exists (lift_closed U); split; [exact (lift_closed_typed G _ _ typed)|exact (lift_closed_typed G _ _ formed)]]).
   pose proof (root s (ex_intro _ U (conj typed formed))); lia.
 - split; [now apply inside_live|]. eapply bound_to_safe; [exact wfG|exact (lift_closed_typed G _ _ term)|].
   exact (semantic _ _ _ _ under).
Qed.

Lemma feed_price {n} (G:Ctx nat n) f k d :
 @wf nat RankSorts n G -> 14<=d -> expression G d f -> expression G d (feed f k).
Proof.
 intros wfG lim head. destruct (ground_families 0 k) as [num [good _]].
 apply combine; [apply combine; [exact head|]|]; eapply lift_small; eauto using numeral_typed,admitted_numeral_typed.
Qed.

Lemma instance_formation P x y z :
 Typed ε (translate_formula P (values x y z)) (𝓤 (level P)).
Proof.
 apply formation; intro i. rewrite Structural.lift_closed_zero.
 dependent elimination i as [fzero|fsucc i]; [apply numeral_typed|].
 dependent elimination i as [fzero|fsucc i]; [apply numeral_typed|].
 dependent elimination i as [fzero|fsucc i]; [apply numeral_typed|inversion i].
Qed.

Theorem splice A B x y z a b
 (okA:Typed ε a (translate_formula A (values x y z)))
 (okB:Typed ε b (Neg (translate_formula B (values x y z)))) :
 let u:=assembled A B x y z (normal_proof a) (normal_proof b) in
 let d:=allowance A B 0 in let T:=sentence_translation (FunctionalSyntax.neg (triple A B)) in
 Typed ε u T /\ RedexBound ε u d /\ exists m, labels ε u m /\ lambda_max m<=d.
Proof.
 set (C:=sentence_translation (triple A B)). set (d:=allowance A B 0).
 pose proof (instance_formation A x y z) as formA.
 pose proof (instance_formation B x y z) as formB.
 pose proof (NegativeLogic.neg_formation _ _ _ formB) as formN.
 destruct (normal_replacement _ _ _ okA formA) as [_ [ta [na _]]].
 destruct (normal_replacement _ _ _ okB formN) as [_ [tb [nb _]]].
 set (an:=normal_proof a) in *. set (bn:=normal_proof b) in *.
 destruct (assembly A B x y z an bn (Nat.max (conservativeRank an) (conservativeRank bn)) ta tb
    (relax an ε _ _ (Nat.le_max_l _ _) (proj2 (fixed_bound _ _ ta)))
    (relax bn ε _ _ (Nat.le_max_r _ _) (proj2 (fixed_bound _ _ tb)))) as [typed _].
 assert (fc:Typed ε C (𝓤 (level (triple A B)))) by (apply formation; intros i; inversion i).
 pose proof (wf_cons _ wf_empty fc) as wfG.
 assert (gd:level (triple A B)<=d) by (unfold d,allowance; lia).
 assert (num:14<=d) by (unfold d,allowance; lia).
 assert (env:environment (ε & C) d) by (apply (extend_bound ε C (level (triple A B)) d); [intro i; inversion i|exact fc|exact gd]).
 assert (body:expression (ε & C) d
    (app (lift_closed bn) (app (feed (feed (feed V0 x) y) z) (lift_closed an)))).
 { apply combine.
   - apply (lift_normal _ _ _ _ _ wfG env tb formN nb).
     unfold d,allowance; cbn [level triple]; unfold arrow_rank; lia.
   - apply combine.
     + repeat apply (feed_price _ _ _ _ wfG num).
       apply leaf; split; [|exact (conj I I)]. intros r hr.
       pose proof (type_rank_unique (ε & C) V0 r _ wfG hr (ex_intro _ (shift C)
         (conj (tV (ε & C) fzero) (weakening RankSorts _ _ C fc)))) as eq. lia.
     + apply (lift_normal _ _ _ _ _ wfG env ta formA na).
       unfold d,allowance; cbn [level triple]; unfold arrow_rank; lia. }
 destruct (λ_inversion RankSorts _ _ _ typed) as (i & family & dom & sub & eq).
 destruct (price _ _ _ body _ wfG sub) as [_ [sub_live sub_safe]].
 pose proof (NegativeLogic.neg_formation _ _ _ fc) as ft.
 assert (head:ranks ε (assembled A B x y z an bn) d).
 { intros r hr. pose proof (type_rank_unique ε _ r _ wf_empty hr (ex_intro _ _ (conj typed ft))) as same_grade.
   unfold d,allowance; lia. }
 assert (live_out:live ε (assembled A B x y z an bn) d) by (exact (conj head sub_live)).
 split; [exact typed|]. split.
 - apply safe_to_bound; split; [|exact sub_safe]. apply (bound_to_safe _ ε _ d wf_empty fc).
   eapply redex_bound_monotone; [exact (conservative_rank_sound _ _ fc)|unfold d,allowance,C; lia].
 - destruct (mark_original _ _ _ wf_empty typed) as [m tag].
   exists m; exact (conj tag (label_bound _ _ _ tag _ live_out)).
Qed.

Definition at_counterstage b p k (bad:~Diagram.T.den k 0 p) :=
 let L:=Specialize.size k (Prefix.stage b) p in
 producer b p k L (normal_proof (proj1_sig (guard_witness b p k)))
   (normal_proof (proj1_sig (negative_witness b p k bad))).

Theorem counterstage_price b p k (bad:~Diagram.T.den k 0 p) :
 let u:=at_counterstage b p k bad in let d:=bill b p 0 in
 Typed ε u (classifier b p) /\ RedexBound ε u d /\ exists m, labels ε u m /\ lambda_max m<=d.
Proof.
 apply splice.
 - rewrite closed_instance; unfold guard_body. rewrite Reading.test_sub. apply proj2_sig.
 - rewrite closed_instance; unfold query_body. rewrite Reading.read_sub. apply proj2_sig.
Qed.

Definition false_query := Reading.H.Not (Reading.H.All
 (Reading.H.Eq (Reading.H.Var 0) (Reading.H.Var 0))).

Lemma false_at_every_stage k : ~Diagram.T.den k 0 false_query.
Proof. intro denied; apply denied; intro x; reflexivity. Qed.

Theorem all_stages_example b k :
 let u:=at_counterstage b false_query k (false_at_every_stage k) in
 Typed ε u (classifier b false_query) /\ RedexBound ε u (bill b false_query 0) /\
 exists m, labels ε u m /\ lambda_max m<=bill b false_query 0.
Proof. apply counterstage_price. Qed.

Print Assumptions counterstage_price.
Print Assumptions all_stages_example.
