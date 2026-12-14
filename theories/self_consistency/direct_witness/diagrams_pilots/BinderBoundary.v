From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import DefEq AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Rank Literals SortBounds.
From Interpretation_of_R Require Import DirectRStructural.
From DirectAlgebra Require Import Algebra.
From DirectCounted Require Import Control.
Import RankEstimate DirectRStructural.Structural.

Definition palette := Nat.max (maxRankLiteral Algebra.empty) (maxRankLiteral Algebra.fork_term).
Lemma quoted_bound data : maxRankLiteral (Algebra.quote data) <= palette.
Proof.
 induction data; cbn [Algebra.quote]; [apply Nat.le_max_l|].
 unfold Algebra.join; rewrite lift_closed_zero.
 cbn [maxRankLiteral]; unfold palette in *; lia.
Qed.
(** Any data package, even a package chosen using the full successful run,
    has the same literal bound. The two applications really return sort j. *)
Theorem fresh_result (worker : Term nat 0) h :
 exists j, forall data, ~ def_equiv nat 0 (app worker (Algebra.quote data)) (DirectCounted.Control.term h j).
Proof.
 exists (S (Nat.max (maxRankLiteral worker) palette)); intros data same.
 pose proof (DirectCounted.Control.returns h (S (Nat.max (maxRankLiteral worker) palette))) as beta.
 assert (to_sort : def_equiv nat 0 (app worker (Algebra.quote data))
   (𝓤 (S (Nat.max (maxRankLiteral worker) palette)))) by (etransitivity;eassumption).
 apply equiv_sort_reduction in to_sort. apply reachable_sort_literal in to_sort.
 cbn [maxRankLiteral] in to_sort; pose proof (quoted_bound data);lia.
Qed.
Print Assumptions fresh_result.

From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import ContextLookupCodes.
From PTSrk.Combinatory Require NativeCanonicity.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes.
From DirectWitness Require Import Observation.
From DirectBinder Require Cursor.
From DirectBinary Require Language.
From DirectCounted Require Binder Transport Execute Checker.
Import Core CommonCodes.
Definition old_code h := Cursor.raw (ContextLookupCodes.encode_ctx (DirectCounted.Control.first (S h))).
Definition new_code := Cursor.raw (ContextLookupCodes.encode_ctx (ε & 𝓤 0)).
Definition direction rev h := if rev : bool then (new_code,old_code h) else (old_code h,new_code).
Lemma unequal rev h : fst (direction rev h) <> snd (direction rev h).
Proof. destruct rev;discriminate. Qed.

(** Specialize the actual success input with the physical proof of both
    applications. A proposed comparison method fails in either direction. *)
Theorem no_raw_method rev h j worker :
 let p := DirectCounted.Control.code (S h) j in
 let w := proj1_sig (DirectCounted.Control.witness (S h) j) in
 let endpoints := direction rev h in
 ~ Typed ε worker (Arrow (Checker.observation Language.Op.ProofQuery p w)
       (Transport.comparison (Algebra.quote (fst endpoints)) (Algebra.quote (snd endpoints)))).
Proof.
 intros p w ends method.
 pose (success := Execute.accepted Language.Op.ProofQuery p w (proj2_sig (DirectCounted.Control.witness (S h) j))).
 destruct (Transport.refute _ _ (unequal rev h)) as [deny checked].
 exact (NativeCanonicity.NativeCanonicity.void_empty _
   (arrow_application _ _ _ _ _ checked (arrow_application _ _ _ _ _ method (proj2_sig success)))).
Qed.
Print Assumptions no_raw_method.

From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From Interpretation_of_R Require Import DirectRCheck.
From DirectWitness Require Import Retained.
Import ListNotations.
Local Abbreviation v := NVar.
Definition delayed_A := NApp (NLam 50 (NSort 0) (v 50)) (v 0).
Definition side rev := if rev : bool then delayed_A else v 0.
Definition telescope rev :=
 [(0,NSort 0); (1,NPi 20 (v 0) (NSort 0));
  (2,NPi 21 (side rev) (NPi 22 (NApp (v 1) (v 21)) (NApp (v 1) (v 21))));
  (3,side (negb rev)); (4,NApp (v 1) (v 3))].
Definition twice_open rev := close (nlams (telescope rev) (napps (v 2) [v 3;v 4]))
 (ltac:(destruct rev;reflexivity)).
Definition result_open rev := close (npis (telescope rev) (NApp (v 1) (v 3)))
 (ltac:(destruct rev;reflexivity)).
Theorem transported rev : Typed ε (twice_open rev) (result_open rev).
Proof. destruct rev; Retained.check_term. Qed.
Print Assumptions transported.

From PTSrk.NormalizationComplexity Require Import Morphisms.
From DirectWitness Require Import Run.
From DirectSubtraction Require Import Folds.
Definition leibniz l r := NPi 90 (nArrow Algebra.C (NSort 4))
 (nArrow (NApp (v 90) l) (NApp (v 90) r)).
Definition substitution_family := close (nlams [(0,Algebra.C);(1,Algebra.C)]
 (leibniz (v 0) (v 1))) eq_refl.
Definition subst_type {n} (l r:Term nat n) :=
 Syntax.app (Syntax.app (lift_closed substitution_family) l) r.
Definition restrict_term := Run.compile_open
 (NLam 2 (leibniz (v 0) (v 1))
   (napps (v 2) [NApp (NClosed Folds.family) (v 0);NApp (NClosed Folds.refl) (v 0)])).
Lemma restrict_open : Typed (Algebra.context 7) restrict_term
 (Arrow (subst_type (Run.variable 0) (Run.variable 1))
        (Transport.comparison (Run.variable 0) (Run.variable 1))).
Proof.
 eapply (HeadConversionCheck.infer_from_sorted 512);
 [apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity
 |eapply(HeadConversionCheck.infer_sound 512);[apply(RkCheck.check_ctx_sound 512);vm_compute;reflexivity|vm_compute;reflexivity]
 |vm_compute;reflexivity].
Qed.
Definition restrict l r :
 { t | Typed ε t (Arrow (subst_type (Algebra.quote l) (Algebra.quote r))
                        (Transport.comparison (Algebra.quote l) (Algebra.quote r))) }.
Proof.
 pose proof (typing_replace _ _ _ restrict_open 0 ε
   (fun i => Algebra.values [l;r] (Run.number i))) as H.
 specialize (H ltac:(intro i; rewrite Algebra.lookup,replace_lift_closed,lift_closed_zero;apply Algebra.quote_typed)).
 unfold subst_type,Transport.comparison in H;rewrite replace_arrow in H;
 repeat rewrite replace_application in H;repeat rewrite replace_lift_closed in H.
 eexists;exact H.
Defined.
Theorem no_arbitrary_family rev h j worker :
 let p := DirectCounted.Control.code (S h) j in
 let w := proj1_sig (DirectCounted.Control.witness (S h) j) in
 let ends := direction rev h in
 ~ Typed ε worker (Arrow (Checker.observation Language.Op.ProofQuery p w)
       (subst_type (Algebra.quote (fst ends)) (Algebra.quote (snd ends)))).
Proof.
 intros p w ends method.
 pose (success := Execute.accepted Language.Op.ProofQuery p w
   (proj2_sig (DirectCounted.Control.witness (S h) j))).
 destruct (restrict (fst ends) (snd ends)) as [f reduce].
 destruct (Transport.refute _ _ (unequal rev h)) as [deny checked].
 exact (NativeCanonicity.NativeCanonicity.void_empty _
   (arrow_application _ _ _ _ _ checked (arrow_application _ _ _ _ _ reduce
      (arrow_application _ _ _ _ _ method (proj2_sig success))))).
Qed.
Print Assumptions no_arbitrary_family.
