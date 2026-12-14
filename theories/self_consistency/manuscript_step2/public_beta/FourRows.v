(** Recover the compact beta packet from four independent stored judgments.
    The application packet and the redex scope can live in larger models. *)
From SubstitutionBinders Require Import Ops.
From LocalLookup Require AppGuards PassCast CallerEdge StoredRows.
From RetainedCut Require Seed Lower.
From CutTransform Require SubstRules.
From CutReplay Require PriceValue.
From PublicBeta Require Adjacent.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalHeadRecovery ArithmeticNumericFiniteModel
 ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticClauseInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseInvariant.ArithmeticClauseInvariant.
Local Abbreviation U := (unary TSort).
Local Abbreviation ctx := (binary GExtend).
Local Abbreviation ap := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation stored := CallerEdge.stored.

Lemma prices G Q d D x T (h : derives G (stored Q (tj d D x T))) :
 derives G (Le d Q) * derives G (Le D Q) * derives G (Le x Q) * derives G (Le T Q).
Proof.
 pose (p := PassCast.right _ _ _ _ (PassCast.stored_bound _ _ _ h)).
 pose (q := PassCast.right _ _ _ _ p). pose (r := PassCast.right _ _ _ _ q).
 exact (PassCast.left _ _ _ _ p, PassCast.left _ _ _ _ q,
        PassCast.left _ _ _ _ r, PassCast.right _ _ _ _ r).
Qed.

Lemma natural G V R Q S c n (src : derives G (model V R (Succ V)))
 (dest : derives G (model (Seed.pad Q) S (Succ (Seed.pad Q))))
 (num : derives G (fact R (Succ V) Natural [c;n])) (cost : derives G (Le c Q)) :
 derives G (fact S (Succ (Seed.pad Q)) Natural [c;n]).
Proof.
 eapply (ArithmeticNaturalHeadRecovery.bounded _ _ _ _ _ _ _ Q src dest); [|exact num|exact cost].
 eapply (Seed.charge G Q (invoke Natural [Var 0;Var 0]) (SubstRules.assign [Q]) _
          eq_refl ltac:(rewrite PriceValue.replay_value;vm_compute;lia)).
 intros [|j]; cbn [SubstRules.assign nth]; first [apply reflexive|destruct j;apply zero].
Qed.

Theorem recover G Q K N V R W S d D n ds A B f u t x C ac av bc bv
 (small : derives G (model (Seed.pad Q) K (Succ (Seed.pad Q))))
 (tab : derives G (Projected.model (Seed.pad Q) K N))
 (source_model : derives G (model V R (Succ V))) (dest : derives G (model W S (Succ W)))
 (app : derives G (AppGuards.packet V R d D f u C n A B))
 (dsr : derives G (fact R (Succ V) Natural [ds;Succ n]))
 (ag : derives G (fact R (Succ V) Natural [ac;av])) (bg : derives G (fact R (Succ V) Natural [bc;bv]))
 (scoped : derives G (fact S (Succ W) Scope [n;ap (lam A t) x]))
 (domain : derives G (stored Q (tj d D A (U ac))))
 (family : derives G (stored Q (tj ds (ctx D A) B (U bc))))
 (body : derives G (stored Q (tj ds (ctx D A) t B)))
 (arg : derives G (stored Q (tj d D x A))) :
 derives G (Adjacent.inputs (Seed.pad Q) K N d D n ds A B t x ac av bc bv).
Proof.
 destruct (prices _ _ _ _ _ _ domain) as [[[hd hD] hA] ha].
 destruct (prices _ _ _ _ _ _ family) as [[[hs _] hB] hb].
 destruct (prices _ _ _ _ _ _ body) as [[[_ _] ht] _].
 destruct (prices _ _ _ _ _ _ arg) as [[[_ _] hx] _].
 pose (succ_price := transitive _ _ _ _
   (ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ source_model
      (and_left _ _ _ dsr) (and_right _ _ _ dsr)) hs).
 pose (depth_price := transitive _ _ _ _ (successor_right _ _ _ (reflexive G n)) succ_price).
 pose (children := ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.AppNode
   W S n (lam A t) x dest scoped).
 pose (lambda_children := ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode
   W S n A t dest (and_left _ _ _ children)).
 pose (retrieve := fun j (row : derives G (stored Q j)) =>
   StoredRows.retrieve _ _ _ _ _ _ row small tab (RetainedCut.Seed.start G Q (Succ Zero))).
 apply and_intro.
 - do 9 (apply and_intro; [shelve|]). apply eq_reflexivity. Unshelve.
   + exact (natural _ _ _ _ _ _ _ source_model small ltac:(slot 0 app) hd).
   + exact (Lower.context _ _ _ _ _ _ _ source_model small depth_price hD ltac:(slot 1 app)).
   + exact (Lower.scope _ _ _ _ _ _ _ source_model small depth_price hA ltac:(slot 2 app)).
   + exact (Lower.scope _ _ _ _ _ _ _ source_model small succ_price hB ltac:(slot 3 app)).
   + exact (Lower.scope _ _ _ _ _ _ _ dest small succ_price ht (and_right _ _ _ lambda_children)).
   + exact (Lower.scope _ _ _ _ _ _ _ dest small depth_price hx (and_right _ _ _ children)).
   + exact (natural _ _ _ _ _ _ _ source_model small ag (PassCast.right _ _ _ _ ha)).
   + exact (natural _ _ _ _ _ _ _ source_model small bg (PassCast.right _ _ _ _ hb)).
   + exact (natural _ _ _ _ _ _ _ source_model small dsr hs).
 - apply and_intro; [exact (retrieve _ domain)|].
   apply and_intro; [exact (retrieve _ family)|].
   apply and_intro; [exact (retrieve _ body)|].
   apply and_intro; [exact (retrieve _ arg)|apply eq_reflexivity].
Qed.
Print Assumptions recover.
