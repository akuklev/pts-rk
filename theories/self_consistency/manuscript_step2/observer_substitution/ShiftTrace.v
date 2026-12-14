(** A forward digit history of original Shift rows. At digit i the operand
    is the result of i successive shifts of the initial operand at cutoff k.
    The table arithmetic is shared with the original normal-history codec. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks ArithmeticInductionSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticPrefixRules ArithmeticStrongInduction ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticWitnessAssignments ArithmeticTableAppend ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticExponentLaws.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticStrongInduction.ArithmeticStrongInduction.
Local Abbreviation width:=ArithmeticNormalHistorySyntax.width.
Local Abbreviation limit:=ArithmeticNormalHistorySyntax.limit.
Local Abbreviation append:=ArithmeticNormalHistorySyntax.append.
Local Abbreviation storage:=ArithmeticNormalHistorySyntax.storage.
Definition pair M Q n L k u v:=And (digitF L (width M) (Succ k) u) (And (digitF L (width M) k v) (fact Q (Succ M) Shift [n;v;u])).
Definition row M Q n L k:=exists_block 2 M (pair (up 2 M) (up 2 Q) (up 2 n) (up 2 L) (up 2 k) (Var 1) (Var 0)).
Definition rows M Q n L l:=before (row (shift_term M) (shift_term Q) (shift_term n) (shift_term L) (Var 0)) l.
Lemma pair_rename M Q n L k u v f : rename_formula f (pair M Q n L k u v)=pair (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L) (rename_term f k) (rename_term f u) (rename_term f v).
Proof. unfold pair;cbn [rename_formula];rewrite !bounded_digit_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma row_rename M Q n L k f : rename_formula f (row M Q n L k)=row (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L) (rename_term f k).
Proof. unfold row;rewrite ArithmeticBoundedClauseSyntax.block_rename,pair_rename,!up_rename;reflexivity. Qed.
Lemma rows_rename M Q n L l f : rename_formula f (rows M Q n L l)=rows (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f L) (rename_term f l).
Proof. unfold rows;rewrite before_rename;rewrite row_rename,!rename_shift;reflexivity. Qed.
Lemma pair_subst M Q n L k u v f : subst_formula f (pair M Q n L k u v)=pair (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L) (subst_term f k) (subst_term f u) (subst_term f v).
Proof. unfold pair;cbn [subst_formula];rewrite !bounded_digit_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma row_subst M Q n L k f : subst_formula f (row M Q n L k)=row (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L) (subst_term f k).
Proof. unfold row;rewrite ArithmeticGroundHornSyntax.block_subst,pair_subst,!lifted_up;reflexivity. Qed.
Lemma rows_subst M Q n L l f : subst_formula f (rows M Q n L l)=rows (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f L) (subst_term f l).
Proof. unfold rows,before,BAll;cbn [subst_formula subst_term];rewrite row_subst,!lift_shift;reflexivity. Qed.
Lemma pair_bounded M Q n L k u v : bounded (pair M Q n L k u v).
Proof. unfold pair;apply bounded_and;[apply digit_bounded|apply bounded_and;[apply digit_bounded|apply ArithmeticCheckerFacts.fact_bounded]]. Qed.
Lemma row_bounded M Q n L k : bounded (row M Q n L k).
Proof. apply exists_bounded,pair_bounded. Qed.
Lemma rows_bounded M Q n L l : bounded (rows M Q n L l).
Proof. unfold rows,before;apply bounded_all,bounded_imp;[constructor|apply row_bounded]. Qed.
Definition history M Q n u c l L:=And (Le l M) (And (Le (Succ L) (limit M l)) (And (digitF L (width M) Zero c) (And (digitF L (width M) l u) (rows M Q n L l)))).
Definition length_bound G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (Le l M).
Proof. eapply and_left;exact HH. Defined.
Definition table_range G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (Le (Succ L) (limit M l)).
Proof. eapply and_left;eapply and_right;exact HH. Defined.
Definition initial G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (digitF L (width M) Zero c).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HH. Defined.
Definition last G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (digitF L (width M) l u).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HH. Defined.
Definition trace_rows G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (rows M Q n L l).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HH. Defined.
Lemma history_rename M Q n u c l L f : rename_formula f (history M Q n u c l L)=history (rename_term f M) (rename_term f Q) (rename_term f n) (rename_term f u) (rename_term f c) (rename_term f l) (rename_term f L).
Proof. unfold history;cbn [rename_formula rename_term];rewrite !bounded_digit_rename,rows_rename;reflexivity. Qed.
Lemma history_subst M Q n u c l L f : subst_formula f (history M Q n u c l L)=history (subst_term f M) (subst_term f Q) (subst_term f n) (subst_term f u) (subst_term f c) (subst_term f l) (subst_term f L).
Proof. unfold history;cbn [subst_formula subst_term];rewrite !bounded_digit_subst,rows_subst;reflexivity. Qed.
Lemma history_bounded M Q n u c l L : bounded (history M Q n u c l L).
Proof. unfold history;apply bounded_and;[constructor|];apply bounded_and;[constructor|];apply bounded_and;[apply digit_bounded|];apply bounded_and;[apply digit_bounded|];apply rows_bounded. Qed.
Definition introduce_row G M Q n L k u v (DU:derives G (digitF L (width M) (Succ k) u)) (DV:derives G (digitF L (width M) k v)) (HF:derives G (fact Q (Succ M) Shift [n;v;u])) : derives G (row M Q n L k).
Proof.
 unfold row;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>v|_=>u end)).
 - intros [|[|i]] HI;try lia;apply reflects;first [exact (field_bound G Q (Succ M) Shift [n;v;u] 2 HF)|exact (field_bound G Q (Succ M) Shift [n;v;u] 1 HF)].
 - rewrite pair_subst,!assign_up;unfold pair;apply and_intro;[exact DU|apply and_intro;[exact DV|exact HF]].
Defined.
Definition use_rows G M Q n L l k (HR:derives G (rows M Q n L l)) (HI:derives G (Le (Succ k) l)) : derives G (row M Q n L k).
Proof. pose proof (use_row G _ l k HR HI) as H;unfold inst in H;rewrite row_subst,!instantiate_shift_term in H;exact H. Defined.
Definition preserve_pair G M Q n L l x k u v (HI:derives G (Le (Succ k) l)) (HP:derives G (pair M Q n L k u v)) : derives G (row M Q n (append M L l x) k).
Proof.
 eapply (introduce_row G M Q n (append M L l x) k u v).
 - apply ArithmeticTableAppend.old_digit;[apply successor_monotone;exact HI|eapply and_left;exact HP].
 - apply ArithmeticTableAppend.old_digit;[apply successor_right;exact HI|eapply and_left;eapply and_right;exact HP].
 - eapply and_right;eapply and_right;exact HP.
Defined.
Definition preserve_row G M Q n L l x k (HI:derives G (Le (Succ k) l)) (HR:derives G (row M Q n L k)) : derives G (row M Q n (append M L l x) k).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 M G _ HI) as PI;unfold raise in PI;cbn [rename_formula rename_term] in PI.
 unfold row in HR;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR];unfold raise;rewrite row_rename,ArithmeticNormalHistorySyntax.append_rename.
 eapply (preserve_pair _ (up 2 M) (up 2 Q) (up 2 n) (up 2 L) (up 2 l) (up 2 x) (up 2 k) (Var 1) (Var 0));[apply under;exact PI|apply here].
Defined.
Definition preserve_rows G M Q n L l x (HR:derives G (rows M Q n L l)) : derives G (rows M Q n (append M L l x) l).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite rows_rename in PR.
 unfold rows,before;apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?C _=>change (derives C (row (shift_term M) (shift_term Q) (shift_term n) (append (shift_term M) (shift_term L) (shift_term l) (shift_term x)) (Var 0))) end.
 eapply preserve_row;[apply here|eapply use_rows;[do 2 apply under;exact PR|apply here]].
Defined.
Definition extend_rows G M Q n L l u v (HR:derives G (rows M Q n L l)) (HT:derives G (Le (Succ L) (limit M l))) (HU:derives G (Le (Succ u) (Exp (width M)))) (DV:derives G (digitF L (width M) l v)) (HF:derives G (fact Q (Succ M) Shift [n;v;u])) : derives G (rows M Q n (append M L l u) (Succ l)).
Proof.
 apply ArithmeticPrefixRules.advance;[apply preserve_rows;exact HR|].
 unfold inst;rewrite row_subst,!instantiate_shift_term;cbn [subst_term replace_zero].
 eapply introduce_row;[apply ArithmeticTableAppend.append_digit;[exact HT|exact HU]|apply ArithmeticTableAppend.old_digit;[apply reflexive|exact DV]|exact HF].
Defined.

Definition singleton G M Q n c (HC:derives G (Le c M)) : derives G (history M Q n c c Zero c).
Proof.
 unfold history;apply and_intro;[apply ArithmeticOrderDeductions.zero|].
 apply and_intro;[unfold ArithmeticNormalHistorySyntax.limit;eapply right_equality;[apply exponential,symmetry,ArithmeticMultiplicationLaws.one_right|apply ArithmeticNormalHistoryConstructors.digit_width;exact HC]|].
 apply and_intro;[apply ArithmeticNormalHistoryConstructors.singleton_digit;exact HC|apply and_intro;[apply ArithmeticNormalHistoryConstructors.singleton_digit;exact HC|apply past_zero]].
Defined.
Definition extend G M Q n u v c l L (HH:derives G (history M Q n v c l L)) (HL:derives G (Le (Succ l) M)) (HF:derives G (fact Q (Succ M) Shift [n;v;u])) : derives G (history M Q n u c (Succ l) (append M L l u)).
Proof.
 assert (HU:derives G (Le (Succ u) (Exp (width M)))) by (apply ArithmeticNormalHistoryConstructors.digit_width;apply reflects;exact (field_bound G Q (Succ M) Shift [n;v;u] 2 HF)).
 pose proof (table_range G M Q n v c l L HH) as HT.
 unfold history;apply and_intro;[exact HL|].
 apply and_intro;[apply ArithmeticTableAppend.append_range;[exact HT|exact HU]|].
 apply and_intro;[apply ArithmeticTableAppend.old_digit;[apply successor_monotone,ArithmeticOrderDeductions.zero|exact (initial G M Q n v c l L HH)]|].
 apply and_intro;[apply ArithmeticTableAppend.append_digit;[exact HT|exact HU]|].
 exact (extend_rows G M Q n L l u v (trace_rows G M Q n v c l L HH) HT HU (last G M Q n v c l L HH) HF).
Defined.
Definition table_storage G M Q n u c l L (HH:derives G (history M Q n u c l L)) : derives G (Le L (storage M)).
Proof.
 eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (table_range G M Q n u c l L HH)|].
 apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone;exact (length_bound G M Q n u c l L HH).
Defined.
Print Assumptions extend.
