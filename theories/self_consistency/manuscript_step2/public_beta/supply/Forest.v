(** All four cut receipts for two returns. Neither input to the physical
    pass has to be a constructor. Both universe labels are observed. *)
From SubstitutionBinders Require Import Ops.
From BetaSupply Require Guards Operand.
From RetainedCut Require Seed Lower.
From PublicBeta Require FourRows.
From LocalLookup Require CallerEdge StoredRows PassCast PairedEdge LeanReturn.
From TreePilot Require Complete.
From CutTransform Require SubstRules.
From ProjectedWF Require SameW.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassObservation ArithmeticTermTowerBounds
 ArithmeticNumericFiniteModel ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticScopeViews
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation U := (unary TSort).
Local Abbreviation z := (U (nc 0)).
Local Abbreviation ctx := (binary GExtend).
Local Abbreviation ap := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation stored := CallerEdge.stored.
Local Abbreviation frame := ArithmeticParallelPassObservation.frame.
Local Abbreviation obs := ArithmeticParallelPassObservation.obs.
Definition price K := Seed.pad (it 29 K).
Lemma affordable G K v (paid : derives G (Le K (it 164 v))) : derives G (Le (price K) (it 207 v)).
Proof.
 eapply transitive; [apply Seed.ceiling|]. change 207 with (43+164).
 rewrite ArithmeticTermTowerBounds.iterate_add. exact (ArithmeticTermTowerBounds.monotone 43 _ _ _ paid).
Qed.

Definition receipts W d D ds b a := And (stored W (tj d D z z))
 (And (stored W (tj ds (ctx D z) z z)) (And (stored W (tj ds (ctx D z) (U b) z)) (stored W (tj d D (U a) z)))).
Lemma receipts_ren W d D ds b a f : rename_formula f (receipts W d D ds b a) =
 receipts (rn f W) (rn f d) (rn f D) (rn f ds) (rn f b) (rn f a).
Proof.
 unfold receipts; cbn [rename_formula]. rewrite !StoredRows.stored_ren,!ArithmeticTypedSourceTreeViews.tj_rename,
 !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename. reflexivity.
Qed.

Section Source.
Context (G:list formula) (K V R d D ds n f u T b a:term) (p:nat->term).
Let Q := it 29 K.
Let B := Seed.pad Q.
Context (parent : derives G (stored K (tj d D (ap f u) T)))
 (sm : derives G (model V R (Succ V))) (dn : derives G (fact R (Succ V) Natural [d;n]))
 (sn : derives G (fact R (Succ V) Natural [ds;Succ n])) (cx : derives G (fact R (Succ V) Context [n;D]))
 (sf : derives G (fact R (Succ V) Scope [n;f])) (su : derives G (fact R (Succ V) Scope [n;u]))
 (pm : derives G (frame p)) (fo : derives G (obs p n f (lam z (U b)))) (xo : derives G (obs p n u (U a))).

Lemma at_tables S M (md : derives G (model B S (Succ B))) (tab : derives G (Projected.model B S M)) :
 derives G (receipts B d D ds b a).
Proof.
 destruct (FourRows.prices _ _ _ _ _ _ parent) as [[[hd hD] hfu] _].
 pose (hn := transitive _ _ _ _ (ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ sm
        (and_left _ _ _ dn) (and_right _ _ _ dn)) hd).
 pose (hf := PassCast.left _ _ _ _ (PassCast.right _ _ _ _ hfu)).
 pose (hu := PassCast.right _ _ _ _ (PassCast.right _ _ _ _ hfu)).
 pose (inc := ArithmeticTermTowerBounds.increasing 29 G K).
 pose (up := fun x (h:derives G (Le x K)) => transitive _ _ _ _ h inc).
 assert (room : derives G (Le (it 26 (it 2 K)) Q)) by (apply (ArithmeticTermTowerBounds.height_monotone 28 29);lia).
 pose (fun_run := Guards.scoped_output _ _ _ _ _ _ _ _ _ _ sm sf
   (ArithmeticTermTowerBounds.sum_bound _ _ _ _ hn hf) pm fo md room).
 pose (arg_run := Guards.scoped_output _ _ _ _ _ _ _ _ _ _ sm su
   (ArithmeticTermTowerBounds.sum_bound _ _ _ _ hn hu) pm xo md room).
 pose (fn_price := transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _) (and_left _ _ _ fun_run)).
 pose (arg_price := transitive _ _ _ _ (ArithmeticDigitBounds.extend_left _ _ _) (and_left _ _ _ arg_run)).
 pose (kz := PassCast.left _ _ _ _ (PassCast.right _ _ _ _ fn_price)).
 pose (kb := PassCast.right _ _ _ _ (PassCast.right _ _ _ _ (PassCast.right _ _ _ _ fn_price))).
 pose (ka := PassCast.right _ _ _ _ arg_price).
 pose (kids := ArithmeticScopeViews.node_children G ArithmeticBinaryConstructors.LamNode B S n z (U b)
   md (and_right _ _ _ fun_run)).
 pose (ds_price := Guards.size_of_depth _ _ _ _ _ _ sm sn hn).
 pose (succ_price := transitive _ _ _ _ (ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _ sm
   (and_left _ _ _ sn) (and_right _ _ _ sn)) ds_price).
 pose (ext_price := Guards.extension_size _ _ _ hD).
 pose (depth := FourRows.natural _ _ _ _ _ _ _ sm md dn (up _ hd)).
 pose (next := FourRows.natural _ _ _ _ _ _ _ sm md sn ds_price).
 pose (context0 := Lower.context _ _ _ _ _ _ _ sm md (up _ hn) (up _ hD) cx).
 pose (formation := and_left _ _ _ kids).
 pose (existing := StoredRows.retrieve _ _ _ _ _ _ parent md tab
   (transitive _ _ _ _ inc (RetainedCut.Seed.start G Q (Succ Zero)))).
 pose (wf := SameW.typing_wf _ _ _ _ _ _ _ _ md tab existing).
 pose (domain := Guards.sort_at _ _ _ _ _ _ _ _ md tab depth context0 formation wf
   (up _ hd) (up _ hD) (up _ hn) (zero G Q)).
 assert (caps : SubstRules.fields G Q [d;D;n;ds;z;nc 0;Zero]).
 { intros [|[|[|[|[|[|[|i]]]]]]];cbn [SubstRules.assign nth];
   first [exact (up _ hd)|exact (up _ hD)|exact (up _ hn)|exact ds_price|exact kz|apply zero|destruct i;apply zero]. }
 pose (binder := Guards.extend _ _ _ _ _ _ _ _ md tab depth context0 formation next domain caps).
 pose (extended := Seed.context _ _ _ _ _ _ md context0 formation succ_price ext_price).
 pose (sort_scope := Seed.leaf _ _ _ _ _ _ md (Seed.zero_row _ _ _ md) succ_price (zero G Q)).
 pose (family := Guards.sort_at _ _ _ _ _ _ _ _ md tab next extended sort_scope binder ds_price ext_price succ_price (zero G Q)).
 pose (body := Guards.sort_at _ _ _ _ _ _ _ _ md tab next extended (and_right _ _ _ kids) binder ds_price ext_price succ_price kb).
 pose (operand := Guards.sort_at _ _ _ _ _ _ _ _ md tab depth context0 (and_right _ _ _ arg_run) wf (up _ hd) (up _ hD) (up _ hn) ka).
 unfold receipts. repeat first [apply and_intro | solve [eapply LeanReturn.store; [exact md|exact tab|assumption]]].
Qed.
End Source.

Ltac moved m h :=
 let r := fresh in pose proof (m _ h) as r;
 rewrite ?StoredRows.stored_ren,?model_rename,?fact_rename,?ArithmeticParallelPassObservation.frame_rename,
   ?ArithmeticParallelPassObservation.obs_rename in r;
 cbn [map rename_term] in r;
 rewrite ?ArithmeticTypedSourceTreeViews.tj_rename,?ArithmeticBinaryConstructors.binary_rename,
   ?ArithmeticArgumentPruning.unary_rename in r; exact r.

Theorem from_parent G K V R d D ds n f u T b a p
 (parent : derives G (stored K (tj d D (ap f u) T)))
 (sm : derives G (model V R (Succ V))) (dn : derives G (fact R (Succ V) Natural [d;n]))
 (sn : derives G (fact R (Succ V) Natural [ds;Succ n])) (cx : derives G (fact R (Succ V) Context [n;D]))
 (sf : derives G (fact R (Succ V) Scope [n;f])) (su : derives G (fact R (Succ V) Scope [n;u]))
 (pm : derives G (frame p)) (fo : derives G (obs p n f (lam z (U b)))) (xo : derives G (obs p n u (U a))) :
 derives G (receipts (price K) d D ds b a).
Proof.
 eapply (PairedEdge.tables G (price K)). intros J h S M m md tab. rewrite receipts_ren.
 unfold price in *. rewrite Seed.pad_ren,ArithmeticTermTowerBounds.iterate_rename in md,tab |- *.
 eapply (at_tables J (rn h K) (rn h V) (rn h R) (rn h d) (rn h D) (rn h ds) (rn h n)
   (rn h f) (rn h u) (rn h T) (rn h b) (rn h a) (ArithmeticParallelPassObservation.ren h p));
 first [exact md|exact tab|moved m parent|moved m sm|moved m dn|moved m sn|moved m cx|
   moved m sf|moved m su|moved m pm|moved m fo|moved m xo].
Qed.
Print Assumptions from_parent.
Print Assumptions affordable.
