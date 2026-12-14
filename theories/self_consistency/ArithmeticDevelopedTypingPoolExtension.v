(** Extend an original occurrence clock by keeping its occupied prefix.
    The labels in the additional slots can be chosen independently. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticDiscreteOrder ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitCertificates
  ArithmeticDigitUniqueness ArithmeticFiniteComprehension ArithmeticFiniteChoiceSyntax ArithmeticFiniteChoiceRows
  ArithmeticFiniteChoiceActions ArithmeticFiniteChoice ArithmeticDigitSubstitution ArithmeticClauseFormula
  ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticFiniteRowPool ArithmeticTypingRowDescent
  ArithmeticFusedPathDeclarationApplicationSource ArithmeticHereditaryNormalSetup ArithmeticPositiveMonotonicity ArithmeticFiniteLeastRelation
  ArithmeticPositiveClosureSyntax ArithmeticLeastRowDescent ArithmeticFiniteSetActions ArithmeticFiniteFixedPoint.
Module ArithmeticDevelopedTypingPoolExtension.
Import ArithmeticFiniteRowPool.ArithmeticFiniteRowPool ArithmeticTypingRowDescent.ArithmeticTypingRowDescent
  ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax ArithmeticClauseFormula.ArithmeticClauseFormula.

Local Abbreviation rn := rename_term.
Local Abbreviation twice t := (shift_term (shift_term t)).

Definition pad_at T n j i y := Imp (Le (Succ i) j) (cell T n i y).
Definition padding T n j := pad_at (twice T) (twice n) (twice j) (Var 1) (Var 0).
Lemma pad_ren T n j i y f : rename_formula f (pad_at T n j i y) =
  pad_at (rn f T) (rn f n) (rn f j) (rn f i) (rn f y).
Proof. unfold pad_at;cbn [rename_formula];rewrite cell_ren;reflexivity. Qed.
Lemma pad_sub T n j i y f : subst_formula f (pad_at T n j i y) =
  pad_at (subst_term f T) (subst_term f n) (subst_term f j) (subst_term f i) (subst_term f y).
Proof. unfold pad_at;cbn [subst_formula];rewrite cell_sub;reflexivity. Qed.
Lemma padding_ren T n j f : rename_formula (lift_rename (lift_rename f)) (padding T n j) =
  padding (rn f T) (rn f n) (rn f j).
Proof. unfold padding;rewrite pad_ren,!rename_shift;reflexivity. Qed.

Definition extend_table G T n j k (old : derives G (filled T n j)) :
  derives G (collection (padding T n j) n k).
Proof.
  apply ArithmeticFiniteChoice.total;[unfold padding,pad_at;apply bounded_imp;[constructor|apply digit_bounded]|].
  pose proof (renaming _ _ S old) as occupied;rewrite filled_ren in occupied.
  apply all_intro,imp_intro,imp_intro.
  eapply or_elim;[apply classical with (A:=Le (Succ (Var 0)) (shift_term j))| |].
  - eapply ex_elim;[eapply use_filled;[relax occupied|apply here]|].
    apply fresh_exists,and_intro;[eapply and_left;apply here|].
    apply imp_intro,under;eapply and_right;apply here.
  - apply (ex_intro _ _ Zero);cbn [inst subst_formula subst_term replace_zero].
    rewrite instantiate_shift_term. apply and_intro;[apply zero|].
    unfold padding,pad_at;cbn [subst_formula subst_term replace_zero];rewrite !instantiate_shift_term.
    apply imp_intro,false_elim;eapply imp_elim;[apply under,here|apply here].
Defined.

Definition keep_cell G T U n j k i x (copy : derives G (rows (padding T n j) U (Succ n) n k))
  (inc : derives G (Le j k)) (hi : derives G (Le (Succ i) j)) (old : derives G (cell T n i x)) :
  derives G (cell U n i x).
Proof.
  pose proof (sample_at G (padding T n j) U n k i copy (transitive _ _ _ _ hi inc)) as found.
  unfold sample,padding in found;rewrite pad_sub in found.
  cbn [subst_term lift_subst replace_zero] in found.
  rewrite !ArithmeticDigitSubstitution.lift_shift,!instantiate_shift_term in found.
  pose proof (renaming _ _ S old) as prev;rewrite cell_ren in prev.
  eapply ex_elim;[exact found|]. unfold shift_formula;rewrite cell_ren.
  eapply ArithmeticFiniteComprehension.value_equality;
    [eapply cell_unique;[eapply imp_elim;[eapply and_right;eapply and_right;apply here|apply under;exact (renaming _ _ S hi)]|apply under;exact prev]
    |eapply and_left;eapply and_right;apply here].
Defined.

Definition keep_label G T U n j k x (copy : derives G (rows (padding T n j) U (Succ n) n k))
  (inc : derives G (Le j k)) (old : derives G (listed T n j x)) : derives G (listed U n k x).
Proof.
  pose proof (renaming _ _ S copy) as cp;rewrite ArithmeticFiniteChoiceActions.rows_rename,padding_ren in cp.
  pose proof (renaming _ _ S inc) as lim.
  eapply ex_elim;[exact old|]. unfold shift_formula;rewrite listed_ren.
  eapply list_at;[eapply transitive;[eapply and_left;eapply and_right;apply here|apply under;exact lim]|].
  eapply keep_cell;[apply under;exact cp|apply under;exact lim|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.

Definition inclusion G p A B L M n (prefix : derives G (before (Imp A B) n))
  (old : derives G (least (ArithmeticLeastRowDescent.restrict p A) L n))
  (bound : derives G (Le M (ArithmeticFiniteSetActions.capacity n)))
  (new : derives G (least (ArithmeticLeastRowDescent.restrict p B) M n)) :
  derives G (ArithmeticPositiveMonotonicity.included L M n).
Proof.
  eapply ArithmeticFiniteLeastRelation.below_included;[exact old|exact bound|].
  pose proof (fresh_all _ _ prefix) as embed.
  pose proof (fresh_all _ _ (ArithmeticFiniteLeastRelation.least_closed _ _ _ _ new)) as closed'.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[relax closed'|apply under,under,here]|apply under,here]|].
  apply and_intro;[|eapply and_right;apply here].
  eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[relax embed|apply under,under,here]|apply under,here]|eapply and_left;apply here].
Defined.

Definition coverage G T U n j k (copy : derives G (rows (padding T n j) U (Succ n) n k))
  (inc : derives G (Le j k)) : derives G (before (Imp (labels T n j) (labels U n k)) n).
Proof.
  pose proof (renaming _ _ S copy) as cp;rewrite ArithmeticFiniteChoiceActions.rows_rename,padding_ren in cp.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply keep_label;[relax cp|relax (renaming _ _ S inc)|apply here].
Defined.

Local Definition moved G J f := forall A, derives G A -> derives J (rename_formula f A).
Local Definition with_pool G R n k X (choice : derives G (collection R n k))
  (use : forall J f, moved G J f -> forall T, derives J (Le T (storage (rn f n) (rn f k))) ->
    derives J (rows (rename_formula (lift_rename (lift_rename f)) R) T (Succ (rn f n)) (rn f n) (rn f k)) ->
    derives J (rename_formula f X)) : derives G X.
Proof.
  eapply ex_elim;[exact choice|]. eapply (use _ S _ (Var 0));
    [eapply and_left;apply here|eapply and_right;eapply and_right;apply here].
  Unshelve. intros A h;apply under;exact (renaming _ _ S h).
Defined.
Local Definition with_least G O T k X
  (use : forall J f, moved G J f -> forall L, derives J (Le L (capacity (carrier (rename_parameters f O)))) ->
    derives J (least (restricted (rename_parameters f O) (rn f T) (rn f k)) L (carrier (rename_parameters f O))) ->
    derives J (rename_formula f X)) : derives G X.
Proof.
  eapply ex_elim;[exact (ArithmeticFiniteLeastRelation.construct_least _ (restricted O T k) (carrier O)
    (restricted_bounded _ _ _))|]. eapply (use _ S _ (Var 0));[eapply and_left;apply here|].
  rewrite <-restricted_ren;eapply and_right;apply here.
  Unshelve. intros A h;apply under;exact (renaming _ _ S h).
Defined.
Local Ltac carry mv h name law := pose proof (mv _ h) as name;rewrite law in name.


Theorem raise_clock G O j k x (inc : derives G (Le j k)) (fit : derives G (Le k (carrier O)))
  (bound : derives G (Le (Succ x) (carrier O))) (old : derives G (result false O j x)) :
  derives G (result false O k x).
Proof.
  eapply use_point;[exact old|]. intros J f mv T L ht hl point0;rewrite result_ren.
  pose (old_state := and_left _ _ _ point0).
  pose (accepted := and_right _ _ _ point0).
  pose (clock := mv _ fit). pose (room := mv _ inc). pose (visible := mv _ bound).
  eapply with_pool;[exact (extend_table J T _ _ (rn f k) (and_left _ _ _ old_state))|].
  intros K g push U hu copy;rewrite result_ren,padding_ren in *.
  pose (covered := coverage _ _ _ _ _ _ copy (push _ room)).
  pose (occupied := filled_rows _ _ _ _ _ copy).
  carry push old_state st state_ren. carry push accepted row0 ArithmeticFiniteSetActions.member_rename.
  pose (room' := push _ clock). pose (visible' := push _ visible).
  eapply (with_least K (rename_parameters g (rename_parameters f O)) U (rn g (rn f k))).
  intros H h lift M hm new;rewrite result_ren.
  carry lift st old' state_ren. carry lift row0 accepted' ArithmeticFiniteSetActions.member_rename.
  carry lift occupied full' filled_ren.
  pose proof (lift _ covered) as pref;rewrite before_rename in pref;cbn [rename_formula] in pref;rewrite !labels_ren in pref.
  eapply pack;[exact (lift _ room')|exact (lift _ hu)|exact hm|].
  apply and_intro;[apply and_intro;[exact full'|exact new]|].
  eapply ArithmeticPositiveMonotonicity.use_included;[|exact (lift _ visible')|exact accepted'].
  eapply inclusion;[exact pref|exact (and_right _ _ _ old')|exact hm|exact new].
Qed.

Theorem occurrence G Q j k n C t A (inc : derives G (Le j k)) (fit : derives G (Le k (carrier Q)))
  (old : derives G (ArithmeticFusedPathDeclarationApplicationSource.occurrence Q j n C t A)) :
  derives G (ArithmeticFusedPathDeclarationApplicationSource.occurrence Q k n C t A).
Proof.
  apply and_intro;[exact (and_left _ _ _ old)|].
  eapply raise_clock;[exact inc|exact fit|eapply and_left;eapply and_left;exact old|exact (and_right _ _ _ old)].
Qed.
End ArithmeticDevelopedTypingPoolExtension.
Print Assumptions ArithmeticDevelopedTypingPoolExtension.raise_clock.
Print Assumptions ArithmeticDevelopedTypingPoolExtension.occurrence.
