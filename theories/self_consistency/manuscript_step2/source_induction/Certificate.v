(** Original-tree assembly using the literal source rules. *)
From SourceInduction Require Export BinderSite BetaRule.
From BinderLambda Require LambdaPacket.
From SourceInduction Require VariableRule ApplicationEquality.
Import ListNotations ArithmeticClauseFormula.ArithmeticClauseFormula ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Definition shape3 := fst (snd (snd (snd all_layouts))).
Definition shape11 := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts))))))))))).
Definition shape13 := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts))))))))))))).
Definition shape14 := fst (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd (snd all_layouts)))))))))))))).

Theorem operations k (wide:814<=k):original_builders k original.
Proof.
 apply with_context_rules;[lia|]. unfold rest.
 split; [apply sort_builder;lia|]. split; [exact (VariableRule.original_variable k wide)|].
 split; [apply product_builder;lia|]. split; [apply lambda_builder;lia|].
 split; [apply application_builder;lia|]. split; [apply conversion_builder;lia|].
 split; [apply reflexivity_builder;lia|]. split; [apply symmetry_builder;lia|].
 split; [apply transitivity_builder;lia|]. split; [apply beta_builder;lia|].
 split; [apply (original_product_equality k ltac:(lia))|].
 split; [exact (LambdaPacket.original_lambda_equality k wide)|]. split; [exact (ApplicationEquality.application_equality_builder k ltac:(lia))|].
 split; [apply equality_conversion_builder;lia|exact tt].
Qed.
Definition output M T b i c j := ArithmeticBoundedQuantifierBlocks.exists_block 1 M
 (And (digit (up 1 T) (up 1 b) (up 1 i) (Var 0)) (completed (Var 0) (up 1 c) (up 1 j))).
Lemma output_ren M T b i c j f:rename_formula f (output M T b i c j)=
 output (rn f M) (rn f T) (rn f b) (rn f i) (rn f c) (rn f j).
Proof. unfold output;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn [rename_formula];rewrite
 ArithmeticBoundedDigitSubstitution.bounded_digit_rename,completed_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma put G M T b i c j out (fit:derives G (Le out M)) (atrow:derives G (digit T b i out)) (p:derives G (completed out c j)):
 derives G (output M T b i c j).
Proof. eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>out));[intros;exact fit|].
 cbn [subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,completed_sub,!ArithmeticLocalAssignments.assign_up.
 apply and_intro;assumption.
Qed.
Theorem scheduled_root k (wide:814<=k) G e c j p l
 (M:certificate G e) (A:derives G (frame e)) (F:derives G (source e c j))
 (B:derives G (binary_row (e 0) (e 1) c p l)) (fits:derives G (Le (index k (e 6) l) (e 2))):
 derives G (output (e 3) (e 5) (e 4) (index k (e 6) l) c j).
Proof.
 eapply (with_digit _ _ _ _ _ _ _ (and_left _ _ _ A) fits);intros J f out mf bound digit0. rewrite output_ren.
 apply (put _ _ _ _ _ _ _ out bound digit0). rewrite <-actual.
 moved mf A frame0. unfold certificate in M. moved mf M model0. moved mf B binary0. moved mf fits height0.
 pose proof (mf _ F) as src;rewrite source_rename in src. rewrite index_ren in digit0.
 exact (assemble _ _ small (operations _ wide) J (acted f e) _ _ _ _ _ out model0 frame0 src binary0 (reflexive _ _) height0 bound digit0).
Qed.
Print Assumptions operations.
Print Assumptions scheduled_root.

Definition inference k (e:nat->term) c j p l := Imp
 (And (ArithmeticCheckerFacts.model (e 0) (e 1) (Succ (e 0)))
  (And (frame e) (And (source e c j)
   (And (binary_row (e 0) (e 1) c p l) (Le (index k (e 6) l) (e 2))))))
 (output (e 3) (e 5) (e 4) (index k (e 6) l) c j).
Theorem deduction k (wide:814<=k) e c j p l :
 derives [] (inference k e c j p l).
Proof.
 apply imp_intro. let premise:=top_h in
 eapply (scheduled_root k wide _ e c j p l);
 [exact (and_left _ _ _ premise)|exact (and_left _ _ _ (and_right _ _ _ premise))|
 exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ premise)))|
 exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ premise))))|
 exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ premise))))].
Qed.
Lemma bounded_completed cap c j:bounded (completed cap c j).
Proof. rewrite <-actual;apply ArithmeticFiniteSetActions.substitution_bounded,small. Qed.
Theorem bounded_inference k e c j p l:bounded (inference k e c j p l).
Proof.
 unfold inference,frame,source,binary_row,output.
 repeat first [apply ArithmeticTowerSyntax.segment_bounded|apply ArithmeticHornModelSubstitution.original_model_bounded|
  apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticBoundedDigits.digit_bounded|apply bounded_completed|
  apply bounded_and|apply bounded_imp|apply ArithmeticBoundedQuantifierBlocks.exists_bounded|constructor].
Qed.
Definition sentence k := Nat.iter 12 All (inference k (fun i=>Var (4+i)) (Var 3) (Var 2) (Var 1) (Var 0)).
Theorem closed k (wide:814<=k):derives [] (sentence k).
Proof. unfold sentence;cbn [Nat.iter];do 12 apply all_intro;apply deduction;assumption. Qed.
Corollary closed_814 : derives [] (sentence 814).
Proof. apply closed;lia. Qed.
Print Assumptions closed_814.
Print Assumptions bounded_inference.
Print Assumptions closed.
