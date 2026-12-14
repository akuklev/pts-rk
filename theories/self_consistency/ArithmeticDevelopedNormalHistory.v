(** A signed occurrence with zero redex cap has an offset-only history
    between the same two physical vertices as its mixed history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
  ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticPairDeductions ArithmeticFactTransport ArithmeticFusedSymbolicZeroSweep
  ArithmeticLiftedPassInvariant EAProofTactics ArithmeticBoundedQuantifierBlocks
  ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction
  ArithmeticUniformStampObservers ArithmeticLiftedPassStorage ArithmeticLiftedPassRows
  ArithmeticFusedOccurrenceCopyTree ArithmeticFusedOccurrenceCopyOffsetEdge
  ArithmeticFusedPathClosure ArithmeticDevelopedObservedNode ArithmeticDevelopedQueryPath
  ArithmeticDevelopedOffsetPrefix ArithmeticDevelopedPathInvariant
  ArithmeticDevelopedNormalObserver
  ArithmeticDevelopedNormalClass ArithmeticDevelopedNormalSupply ArithmeticDevelopedZeroOriginOffset
  ArithmeticDevelopedZeroOriginPath ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.

Module ArithmeticDevelopedNormalHistory.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
  EAProofTactics.TransportLift.

Local Abbreviation rn := rename_term.
Local Abbreviation key := ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation cap := ArithmeticDevelopedNormalObserver.carrier.
Local Abbreviation bank := ArithmeticDevelopedNormalObserver.observer.
Local Abbreviation normal := ArithmeticDevelopedNormalClass.normal.
Local Abbreviation prefix := ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation mixed := ArithmeticDevelopedQueryPath.path.
Local Abbreviation bounds := ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation models := ArithmeticUniformStampObservers.models.
Local Abbreviation ready := ArithmeticLiftedPassStorage.ready.
Local Abbreviation ranked := ArithmeticRankedRedexProgram.model.
Local Abbreviation mark := ArithmeticRankedRedexProgram.fact.

Local Definition history p (_ : term) n t l src Z :=
  And (prefix p src (key n t l)) (Or (Eq (key n t l) src) (normal (cap p) Z n t l)).

Local Definition motive := ArithmeticRankedOccurrenceInduction.Motive history
  (fun p d n t l src Z => ltac:(
    apply bounded_and; [apply ArithmeticDevelopedOffsetPrefix.path_bounded|];
    apply bounded_or; [apply bounded_eq|];
    apply ArithmeticBoundedQuantifierBlocks.exists_bounded, ArithmeticCheckerFacts.fact_bounded))
  (fun p q d n t l src Z E => ltac:(
    unfold history; rewrite (ArithmeticDevelopedOffsetPrefix.path_ext p q _ _ E),
      (ArithmeticDevelopedZeroOriginPath.cap_ext p q E); reflexivity))
  (fun p d n t l src Z f => ltac:(
    unfold history; cbn [rename_formula]; rewrite ArithmeticDevelopedOffsetPrefix.path_ren,
      !ArithmeticFusedOccurrenceCopyTree.key_ren, ArithmeticDevelopedNormalClass.normal_ren,
      ArithmeticDevelopedNormalSupply.carrier_ren; reflexivity))
  (fun p d n t l src Z f => ltac:(
    unfold history; cbn [subst_formula]; rewrite ArithmeticDevelopedOffsetPrefix.path_sub,
      !ArithmeticFusedOccurrenceCopyTree.key_sub, ArithmeticDevelopedNormalClass.normal_sub,
      ArithmeticDevelopedZeroOriginPath.cap_sub; reflexivity)).

Local Lemma normal_offset G p R Z Y U T n t l k amount m u
  (store : bank G p R Z Y U T) (mp : derives G (models p))
  (before : derives G (normal (cap p) Z n t l))
  (edge : derives G (ArithmeticFusedOccurrenceCopyOffsetEdge.edge p k amount t u))
  (target : derives G (ArithmeticDevelopedObservedNode.now p m u l)) :
  derives G (normal (cap p) Z m u l).
Proof.
  eapply (ArithmeticDevelopedNormalClass.open_normal _ _ _ _ _ _ _ before).
  intros J f g h mv row.
  rewrite ArithmeticDevelopedNormalClass.normal_ren, ArithmeticDevelopedNormalSupply.carrier_ren.
  rewrite ArithmeticDevelopedNormalSupply.carrier_ren in row.
  pose (store' := ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ mv store).
  eapply ArithmeticDevelopedZeroOriginOffset.observed.
  - exact store'.
  - lift mv mp ArithmeticUniformStampObservers.models_ren.
  - exact (ArithmeticDevelopedNormalObserver.ranks _ _ _ _ _ _ _ store').
  - exact row.
  - lift mv edge ArithmeticFusedOccurrenceCopyOffsetEdge.edge_ren.
  - lift mv target ArithmeticDevelopedObservedNode.now_ren.
Qed.

Local Abbreviation at_node := (ArithmeticRankedOccurrenceInduction.test motive).

Local Lemma instance_at p v n t l src Z :
  inst v (at_node (ren S p) Zero n t l src Z) =
  at_node p Zero (subst_term (replace_zero v) n) (subst_term (replace_zero v) t)
    (subst_term (replace_zero v) l) (subst_term (replace_zero v) src) (subst_term (replace_zero v) Z).
Proof.
  unfold inst. rewrite ArithmeticRankedOccurrenceInduction.test_subst.
  apply ArithmeticRankedOccurrenceInduction.test_ext. intro k. apply instantiate_shift_term.
Qed.

Local Lemma fixed_pass G p n t l u a src Z
  (same : derives G (And (Eq u t) (Eq a l)))
  (before : derives G (history p Zero n t l src Z)) :
  derives G (history p Zero n u a src Z).
Proof.
  pose (term_cast := eq_subst G t u
    (at_node (ren S p) Zero (shift_term n) (Var 0) (shift_term l) (shift_term src) (shift_term Z))
    (symmetry _ _ _ (and_left _ _ _ same))).
  pose (mark_cast := eq_subst G l a
    (at_node (ren S p) Zero (shift_term n) (shift_term u) (Var 0) (shift_term src) (shift_term Z))
    (symmetry _ _ _ (and_right _ _ _ same))).
  rewrite !instance_at, !instantiate_shift_term in term_cast, mark_cast.
  exact (mark_cast (term_cast before)).
Qed.

(** The physical depth can change when an unchanged marked term is
    copied into a smaller context. Only the raw term and stamp identify
    the foreign zero-cap row used before the first offset. *)
Local Lemma original_at G V tab source_depth n t l m u a g h
  (same : derives G (Eq (key m u a) (key n t l)))
  (row : derives G (mark tab V Zero source_depth t l g h)) :
  derives G (mark tab V Zero source_depth u a g h).
Proof.
  pose (payload := ArithmeticPairDeductions.second _ _ _ _ _ same).
  pose (subject := ArithmeticPairDeductions.first _ _ _ _ _ payload).
  pose (stamp := ArithmeticPairDeductions.second _ _ _ _ _ payload).
  eapply ArithmeticFactTransport.transport; [|exact row];
    repeat first [split|exact tt|apply eq_reflexivity|apply symmetry; assumption].
Qed.

Local Lemma original_sweep G p q V F w tab d n t l g h u a
  (source : derives G (ranked V F w tab)) (row : derives G (mark tab V Zero d t l g h))
  (tables : derives G (ready p q)) (step : derives G (ArithmeticLiftedPassRows.edge p n t l u a)) :
  derives G (And (Eq u t) (Eq a l)).
Proof.
  pose (W := fun k => nth k [V;tab;F;w] Zero).
  exact (ArithmeticFusedSymbolicZeroSweep.fixed G W (ArithmeticLiftedPassStorage.fields p)
    d t l g h n u a source row (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tables))) step).
Qed.

Local Lemma advance G p q R Z Y U T V F w tab d n t l g h
  (store : bank G p R Z Y U T) (mp : derives G (models p)) (r : derives G (ready p q))
  (M : derives G (ranked V F w tab)) (signed : derives G (mark tab V Zero d t l g h)) :
  ArithmeticDevelopedPathInvariant.advances G motive p (key n t l) Z.
Proof.
  intros J f s bit mv fit motion before.
  change (derives J (history (ren f p) Zero (s 0) (s 1) (s 2) (rn f (key n t l)) (rn f Z))) in before.
  rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in before.
  change (derives J (history (ren f p) Zero (ArithmeticDevelopedPathInvariant.depth s bit)
    (s 4) (ArithmeticDevelopedPathInvariant.label s bit) (rn f (key n t l)) (rn f Z))).
  rewrite ArithmeticFusedOccurrenceCopyTree.key_ren.
  eapply or_elim; [exact (and_right _ _ _ before)| |].
  all: match goal with |- derives (?H :: _) _ =>
    pose (more := fun D (v : derives G D) => under J H _ (mv _ v));
    pose (store' := ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ more store);
    assert (machine : derives (H :: J) (models (ren f p))) by
      (lift more mp ArithmeticUniformStampObservers.models_ren);
    assert (tables : derives (H :: J) (ready (ren f p) (ren f q))) by
      (lift more r ArithmeticLiftedPassStorage.ready_ren)
  end.
  - assert (original : derives _ (ranked (rn f V) (rn f F) (rn f w) (rn f tab))) by
      (lift more M ArithmeticRankedRedexProgram.model_rename).
    pose (row := original_at _ (rn f V) (rn f tab) (rn f d)
      (rn f n) (rn f t) (rn f l) (s 0) (s 1) (s 2) (rn f g) (rn f h) (here _ _)
      ltac:(lift more signed ArithmeticRankedRedexProgram.fact_rename)).
    destruct bit.
    + apply and_intro.
      * apply under. eapply ArithmeticFusedPathClosure.compose;
          [exact (and_left _ _ _ before)|exact (ArithmeticDevelopedOffsetPrefix.one _ _ _ fit motion)].
      * apply or_right. eapply ArithmeticDevelopedZeroOriginOffset.observed;
          [exact store'|exact machine|exact original|exact row|
           apply under; ea_project motion|apply under; ea_project motion].
    + eapply fixed_pass; [|apply under; exact before].
      eapply original_sweep;
        [exact original|exact row|exact tables|apply under; exact (and_left _ _ _ motion)].
  - destruct bit.
    + apply and_intro.
      * apply under. eapply ArithmeticFusedPathClosure.compose;
          [exact (and_left _ _ _ before)|exact (ArithmeticDevelopedOffsetPrefix.one _ _ _ fit motion)].
      * apply or_right. eapply normal_offset;
          [exact store'|exact machine|apply here|
           apply under; ea_project motion|apply under; ea_project motion].
    + eapply fixed_pass; [|apply under; exact before].
      eapply ArithmeticDevelopedNormalClass.fixed;
        [exact store'|exact tables|apply under; exact (and_left _ _ _ motion)|apply here].
Qed.

Local Lemma move_bounds G p n t l J f
  (mv : ArithmeticSourceModelWitnesses.extends G J f) (fit : bounds G p n t l) :
  bounds J (ren f p) (rn f n) (rn f t) (rn f l).
Proof.
  destruct fit as [[N E] L]. repeat split; rewrite <- ArithmeticUniformStampObservers.rank_ren;
    first [exact (mv _ N)|exact (mv _ E)|exact (mv _ L)].
Qed.

Local Lemma along G p q V F w tab d n t l g h m u a R Z Y U T
  (store : bank G p R Z Y U T)
  (M : derives G (ranked V F w tab)) (signed : derives G (mark tab V Zero d t l g h))
  (mp : derives G (models p)) (r : derives G (ready p q))
  (src : bounds G p n t l) (dst : bounds G p m u a)
  (walk : derives G (mixed p (key n t l) (key m u a))) :
  derives G (history p Zero m u a (key n t l) Z).
Proof.
  eapply (ArithmeticDevelopedPathInvariant.along G motive p (key n t l) Z _ _ _ _ _ _ src dst walk).
  - apply and_intro; [|apply or_left, eq_reflexivity].
    apply ArithmeticFusedPathClosure.identity, ArithmeticDevelopedQueryPath.bounded_code;
      destruct src as [[N E] L]; assumption.
  - intros K k more. rewrite ArithmeticFusedOccurrenceCopyTree.key_ren.
    eapply (advance K (ren k p) (ren k q) _ _ _ _ _
      (rn k V) (rn k F) (rn k w) (rn k tab) (rn k d) _ _ _ (rn k g) (rn k h)
      (ArithmeticDevelopedNormalSupply.lift _ _ _ _ _ _ _ _ _ more store)).
    + lift more mp ArithmeticUniformStampObservers.models_ren.
    + lift more r ArithmeticLiftedPassStorage.ready_ren.
    + lift more M ArithmeticRankedRedexProgram.model_rename.
    + lift more signed ArithmeticRankedRedexProgram.fact_rename.
Qed.

Theorem offsets_at G p q V F w tab d n t l g h m u a
  (M : derives G (ranked V F w tab)) (signed : derives G (mark tab V Zero d t l g h))
  (mp : derives G (models p)) (r : derives G (ready p q))
  (src : bounds G p n t l) (dst : bounds G p m u a)
  (walk : derives G (mixed p (key n t l) (key m u a))) :
  derives G (prefix p (key n t l) (key m u a)).
Proof.
  eapply (ArithmeticDevelopedNormalSupply.fresh G p). intros J f R Z Y U T mv store.
  rewrite ArithmeticDevelopedOffsetPrefix.path_ren, !ArithmeticFusedOccurrenceCopyTree.key_ren.
  eapply and_left. eapply (along J (ren f p) (ren f q) (rn f V) (rn f F) (rn f w) (rn f tab)
    (rn f d) _ _ _ (rn f g) (rn f h) _ _ _ _ _ _ _ _ store).
  - lift mv M ArithmeticRankedRedexProgram.model_rename.
  - lift mv signed ArithmeticRankedRedexProgram.fact_rename.
  - lift mv mp ArithmeticUniformStampObservers.models_ren.
  - lift mv r ArithmeticLiftedPassStorage.ready_ren.
  - exact (move_bounds _ _ _ _ _ _ _ mv src).
  - exact (move_bounds _ _ _ _ _ _ _ mv dst).
  - pose proof (mv _ walk) as trace.
    rewrite ArithmeticDevelopedQueryPath.path_ren, !ArithmeticFusedOccurrenceCopyTree.key_ren in trace.
    exact trace.
Qed.
Definition offsets G p q V F w tab n t l g h m u a :=
  offsets_at G p q V F w tab n n t l g h m u a.

(** Any later physical pass fixes the marked term, at the actual depth
    and for arbitrary grades. A changed marked copy is therefore necessary
    for an indexed firing to produce a new lambda. *)
Theorem fixed_after G p q V F w tab d n t l g h m u a y b
  (M : derives G (ranked V F w tab)) (signed : derives G (mark tab V Zero d t l g h))
  (mp : derives G (models p)) (r : derives G (ready p q))
  (src : bounds G p n t l) (dst : bounds G p m u a)
  (walk : derives G (mixed p (key n t l) (key m u a)))
  (firing : derives G (ArithmeticLiftedPassRows.edge p m u a y b)) :
  derives G (And (Eq y u) (Eq b a)).
Proof.
  eapply (ArithmeticDevelopedNormalSupply.fresh G p). intros J f R Z Y U T mv store.
  assert (original : derives J (ranked (rn f V) (rn f F) (rn f w) (rn f tab))) by
    (lift mv M ArithmeticRankedRedexProgram.model_rename).
  assert (before : derives J (mark (rn f tab) (rn f V) Zero (rn f d) (rn f t) (rn f l) (rn f g) (rn f h))) by
    (lift mv signed ArithmeticRankedRedexProgram.fact_rename).
  assert (passes : derives J (ready (ren f p) (ren f q))) by
    (lift mv r ArithmeticLiftedPassStorage.ready_ren).
  pose proof (mv _ walk) as trace.
  rewrite ArithmeticDevelopedQueryPath.path_ren, !ArithmeticFusedOccurrenceCopyTree.key_ren in trace.
  pose (seen := along J (ren f p) (ren f q) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ store
    original before ltac:(lift mv mp ArithmeticUniformStampObservers.models_ren) passes
    (move_bounds _ _ _ _ _ _ _ mv src) (move_bounds _ _ _ _ _ _ _ mv dst) trace).
  pose proof (mv _ firing) as step; rewrite ArithmeticLiftedPassInvariant.graph_ren in step.
  eapply or_elim; [exact (and_right _ _ _ seen)| |].
  - eapply original_sweep; [apply under; exact original| |apply under; exact passes|apply under; exact step].
    eapply original_at; [apply here|apply under; exact before].
  - eapply (ArithmeticDevelopedNormalClass.fixed _ (ren f p) (ren f q) R Z Y U T
      (rn f m) (rn f u) (rn f a) (rn f m) (rn f y) (rn f b));
      [destruct store; constructor; apply under; assumption|apply under; exact passes|apply under; exact step|apply here].
Qed.
End ArithmeticDevelopedNormalHistory.
Print Assumptions ArithmeticDevelopedNormalHistory.offsets.
Print Assumptions ArithmeticDevelopedNormalHistory.offsets_at.
Print Assumptions ArithmeticDevelopedNormalHistory.fixed_after.
