(** Compare a genuinely substituted registered occurrence with an actual
    physical rank row after any registered binder offsets. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
  EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
  ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticOperationLeaves ArithmeticSubstitutionNodeView
  ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSelectedStampProgram ArithmeticSelectedStampViews
  ArithmeticSelectedStampStorage ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison
  ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction
  ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticStampCopyViews ArithmeticFusedSymbolicCopyGrade
  ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPathSite ArithmeticFusedSelectedQuerySource
  ArithmeticFusedSelectedIndexedQuery ArithmeticRankedOffsetSupply ArithmeticOffsetSubstitutionSetup
  ArithmeticDevelopedSourceChecks ArithmeticDevelopedSourcePolicy ArithmeticRankStampWitness
  ArithmeticFusedSelectedTypedMarkWitness ArithmeticHereditaryNormalSetup ArithmeticDevelopedRegisteredChildren
  ArithmeticDevelopedOffsetHeadGrade ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree
  ArithmeticDevelopedOffsetInduction ArithmeticDevelopedPrefixSweep ArithmeticDevelopedOffsetSpine
  ArithmeticDevelopedOffsetChildren ArithmeticDevelopedOffsetContractum ArithmeticDevelopedPrefixedSpineFrame
  ArithmeticRankedCompactRows
  ArithmeticOriginalApplicationOccurrences ArithmeticPairDeductions ArithmeticDevelopedFiringDecrease
  ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
  ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.

Module ArithmeticDevelopedRegisteredCopiedGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
  ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cp := ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation cm := ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation select := ArithmeticSelectedStampProgram.selected.
Local Abbreviation reg := ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation track := ArithmeticDevelopedRegisteredChildren.track.
Local Abbreviation grant := ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation src := ArithmeticSelectedLambdaComparison.source.
Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation box := ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation cost := ArithmeticFusedSymbolicCopyGrade.cell.
Local Abbreviation lab := ArithmeticFusedSymbolicCopyGrade.label.

(** A consumer of the outer constructor and stamp. Its only use below is
    instantiated by OffsetHeadGrade.against on the supplied physical path. *)
Local Definition read G u b v := forall k s,
  derives G (Eq (source k s) u) -> derives G (Eq (stamp k s) b) -> derives G (Eq (grade k s) v).
Local Definition reads G u b v := forall J f, ext G J f -> read J (rn f u) (rn f b) (rn f v).
Local Lemma later G u b v J f (mv : ext G J f) (see : reads G u b v) :
  reads J (rn f u) (rn f b) (rn f v).
Proof.
  intros K j more. rewrite !rename_term_comp.
  exact (see K _ (ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ mv more)).
Qed.

Local Lemma read_row G Q d n x l g h u b v (M : derives G (model_at Q))
  (row : derives G (entry Q d n x l g h)) (ex : derives G (Eq x u)) (el : derives G (Eq l b))
  (see : reads G u b v) : derives G (Eq g v).
Proof.
  eapply (invert _ _ _ _ _ _ _ _ _ M row). intros J f mv k s fits ed en et ea eg eh guards kids.
  eapply transitivity; [apply symmetry; exact eg|]. eapply (see J f mv k s);
    [exact (transitivity _ _ _ _ et (mv _ ex))|exact (transitivity _ _ _ _ ea (mv _ el))].
Qed.

Local Lemma node_price G q cb k x e f y l r g j u b v (model : derives G (cm cb))
  (copy : derives G (cp cb k x e (binary (tag q) f y) (lab q g j l r) u b))
  (see : reads G u b v) : derives G (Eq (cost q g) v).
Proof.
  assert (finish : forall K z L R, ext G K z ->
    derives K (Eq (rn z b) (lab q (rn z g) (rn z j) L R)) -> derives K (rename_formula z (Eq (cost q g) v))).
  { intros K z L R mv stamp0.
    pose proof (mv _ copy) as op. rewrite ArithmeticOccurrenceCopyDescent.move_ren, binary_rename in op.
    eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3 (rn z (cb 0))); [|
      exact (ArithmeticSubstitutionNodeView.node_view K q _ _ _ _ _ _ _
        ltac:(lift mv (and_left _ _ _ model) ArithmeticCheckerFacts.model_rename) (and_left _ _ _ op))].
    unfold ArithmeticQuantifierBlocks.raise.
    match goal with |- derives (?H :: ?J) _ =>
      pose (more := ArithmeticSourceModelWitnesses.under_block 3 K (rn z (cb 0)) H);
      pose (raw := and_left _ _ _ (here J H));
      pose (f' := fun i => 3+i);
      pose (judge := later _ _ _ _ _ _ mv see _ f' more)
    end.
    pose proof (more _ stamp0) as mark. cbn [rename_formula] in mark |- *.
    rewrite ArithmeticFusedSymbolicCopyGrade.label_ren in mark.
    rewrite !ArithmeticFusedSymbolicCopyGrade.cell_ren.
    pose (s := ArithmeticFusedSymbolicCopyGrade.locals q (Var 2) (Var 1) (rn f' L) (rn f' R)
      (rn f' (rn z g)) (rn f' (rn z j))).
    pose (out := judge (ArithmeticFusedSymbolicCopyGrade.shape q) s
      ltac:(destruct q; apply symmetry; exact raw) ltac:(destruct q; apply symmetry; exact mark)).
    destruct q; exact out. }
  destruct q.
  - eapply (ArithmeticStampCopyViews.binder G _ _ _ _ e k f y l r Zero j false b);
      [exact (and_right _ _ _ model)|exact (and_right _ _ _ copy)|].
    intros K z L R mv eq _ _. exact (finish K z L R mv eq).
  - eapply (ArithmeticStampCopyViews.binder G _ _ _ _ e k f y l r g j true b);
      [exact (and_right _ _ _ model)|exact (and_right _ _ _ copy)|].
    intros K z L R mv eq _ _. exact (finish K z L R mv eq).
  - eapply (ArithmeticStampCopyViews.application G _ _ _ _ e k f y l r g b);
      [exact (and_right _ _ _ model)|exact (and_right _ _ _ copy)|].
    intros K z L R mv eq _ _. exact (finish K z L R mv eq).
Qed.

Local Lemma guarded G Q cap n t l g h V d m x b price flag cb k U Y W R N u a v
  (M : derives G (model_at Q)) (old : derives G (entry Q cap n t l g h))
  (repM : derives G (model_at V)) (rep : derives G (entry V d m x b price flag))
  (copyM : derives G (cm cb)) (copy : derives G (cp cb k x b t l u a))
  (rawM : derives G (ArithmeticCheckerFacts.model W R (Succ W)))
  (selM : derives G (ArithmeticSelectedStampProgram.model U R (Succ W) Y))
  (selected : derives G (select Y U N k t l price))
  (see : reads G u a v) : derives G (Eq g v).
Proof.
  eapply (invert _ _ _ _ _ _ _ _ _ M old). intros J f mv kind s fits ed en et el eg eh guards kids.
  pose proof (mv _ copy) as action. rewrite ArithmeticOccurrenceCopyDescent.move_ren in action.
  assert (op : derives J (cp (ren f cb) (rn f k) (rn f x) (rn f b) (source kind s) (stamp kind s) (rn f u) (rn f a))).
  { apply and_intro; eapply ArithmeticFactTransport.transport;
      [|exact (and_left _ _ _ action)| |exact (and_right _ _ _ action)];
      repeat first [split|exact tt|apply eq_reflexivity|apply symmetry; assumption]. }
  pose proof (mv _ copyM) as graphs. rewrite ArithmeticOccurrenceCopyDescent.models_ren in graphs.
  pose (next := later _ _ _ _ _ _ mv see).
  eapply transitivity; [apply symmetry; exact eg|]. destruct kind as [[]|[]|[]].
  - eapply (ArithmeticOccurrenceVariableAction.copy _ _ _ _ _ (s 2) (s 3) _ _ _ graphs op).
    intros K z more. split.
    + intros i raw mark. pose (args := fun j:nat => match j with 2 => i | _ => rn z (s 3) end).
      exact (next K z more (Leaf true) args (symmetry _ _ _ raw) (symmetry _ _ _ mark)).
    + intros hit raw mark.
      pose proof (mv _ selected) as sel. rewrite ArithmeticSelectedStampProgram.selected_rename in sel.
      assert (sel' : derives J (select (rn f Y) (rn f U) (rn f N) (rn f k) (unary TVar (s 2)) (s 3) (rn f price))).
      { eapply ArithmeticFactTransport.transport; [|exact sel];
          repeat first [split|exact tt|apply eq_reflexivity|apply symmetry; assumption]. }
      pose proof (more _ sel') as at_hit. rewrite ArithmeticSelectedStampProgram.selected_rename,
        ArithmeticArgumentPruning.unary_rename in at_hit.
      pose proof (mv _ rawM) as raw0. rewrite ArithmeticCheckerFacts.model_rename in raw0.
      pose proof (mv _ selM) as guards0. rewrite ArithmeticSelectedStampProgram.model_rename in guards0.
      pose (eq := ArithmeticSelectedStampViews.variable_across K _ _ _ _ _ _ _ _ _ _ _
        ltac:(lift more raw0 ArithmeticCheckerFacts.model_rename)
        ltac:(lift more (and_left _ _ _ graphs) ArithmeticCheckerFacts.model_rename)
        ltac:(lift more guards0 ArithmeticSelectedStampProgram.model_rename) at_hit hit).
      eapply transitivity; [exact eq|].
      pose proof (mv _ rep) as previous. unfold entry in previous. rewrite fact_rename in previous.
      eapply (read_row K (ren z (ren f V)) _ _ _ _ _ _ _ _ _
        (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv repM))).
      * lift more previous fact_rename.
      * apply symmetry; exact raw.
      * apply symmetry; exact mark.
      * exact (later _ _ _ _ _ _ more next).
  - pose (raw := ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (and_left _ _ _ graphs) (and_left _ _ _ op)).
    pose (mark := ArithmeticStampCopyViews.sort _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ graphs) (and_right _ _ _ op)).
    exact (see J f mv (Leaf false) (fun _ => s 2) (symmetry _ _ _ raw) mark).
  - eapply (node_price J LamNode); [exact graphs|exact op|exact next].
  - eapply (node_price J PiNode _ _ _ _ _ _ _ _ Zero); [exact graphs|exact op|exact next].
  - eapply (node_price J AppNode _ _ _ _ _ _ _ _ _ Zero); [exact graphs|exact op|exact next].
  - eapply (node_price J AppNode _ _ _ _ _ _ _ _ _ Zero); [exact graphs|exact op|exact next].
Qed.

Theorem at_depth G X Z P w I U D V C oh th (a : nat -> term) t T l u b g h
  p n physical mark Q d price flag
  (authorization : derives G (grant X Z P w I U D V C oh th))
  (node : derives G (reg X Z P w a t l u b T g h))
  (route : track G p (a 4) u b n physical mark)
  (table : derives G (model_at Q)) (row : derives G (entry Q d n physical mark price flag)) :
  derives G (Eq g price).
Proof.
  assert (see : reads G u b price).
  { intros J f mv kind s raw label.
    destruct (ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ mv route) as [[start finish] prefix].
    eapply (ArithmeticDevelopedOffsetHeadGrade.against _ _ _ _ _ _ _ _ (ren f Q) _ _ _ kind s
      start finish prefix raw label (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ mv table)).
    unfold entry in row |- *. lift mv row fact_rename. }
  assert (funded : derives G (ArithmeticFusedSelectedPathStart.funded X P w)) by ea_project authorization.
  assert (cfg : derives G (ArithmeticHereditaryNormalSetup.conditions (obs X))) by ea_project authorization.
  assert (graphs : derives G (ArithmeticDevelopedSourceChecks.models X w)) by ea_project authorization.
  assert (signed : derives G (ArithmeticFusedSelectedTypedMarkWitness.signed X Z (w 3) D (w 5) V (w 7) (w 6) oh))
    by ea_project authorization.
  pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ signed)))) as operand.
  change (derives G (entry (src X) Zero (w 3) (w 5) (w 6) (w 7) oh)) in operand.
  unfold entry in operand.
  eapply (ArithmeticRankedOffsetSupply.observer G P ((src X) 0)). intros J f B mv temporary.
  pose (Y := ArithmeticSelectedStampWitness.ren f X). pose (Pf := ArithmeticOffsetSubstitutionSetup.rename_parameters f P).
  pose (ww := ren f w). pose (old := ren f (src X)).
  pose (model := ArithmeticRankedOccurrenceInduction.lift_model _ (src X) _ _ mv (and_left _ _ _ graphs)).
  pose proof (mv _ node) as registered. unfold reg in registered. rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren in registered.
  pose (position := and_right _ _ _ (and_left _ _ _ registered)).
  pose (lifted := ArithmeticFusedSelectedPathSite.ranked J Y Pf ww old
    (rn f (a 0)) (rn f (a 1)) (rn f (a 2)) (rn f (a 4)) (rn f (a 5)) (rn f t) (rn f T)
    Zero (rn f oh) B ltac:(lift mv funded ArithmeticFusedSelectedPathStart.funded_ren)
    (and_intro _ _ _ model ltac:(lift mv operand fact_rename))
    (and_right _ _ _ (and_left _ _ _ position)) ltac:(ea_project (and_right _ _ _ registered)) temporary).
  eapply (guarded J (src Y) Zero (rn f (a 0)) (rn f t) (rn f l) (rn f g) (rn f h)
    (ArithmeticFusedSelectedPathSite.offset_table old Pf B) Zero (rn f (a 4)) (rn f (a 5))
    (ww 6) (ww 7) (rn f oh) (box ww) (rn f (a 3)) (ArithmeticSelectedStampStorage.size (obs Y))
    (ArithmeticSelectedStampWitness.selections Y) (ArithmeticHereditaryNormalSetup.syntax_bound (obs Y))
    (ArithmeticHereditaryNormalSetup.syntax_table (obs Y)) (rn f (a 0)) (rn f u) (rn f b) (rn f price)).
  - lift mv (and_left _ _ _ graphs) ArithmeticRankStampWitness.graph_ren.
  - ea_project (and_right _ _ _ registered).
  - exact temporary.
  - exact lifted.
  - lift mv (and_right _ _ _ (and_right _ _ _ graphs)) ArithmeticOccurrenceCopyDescent.models_ren.
  - exact (and_right _ _ _ (and_right _ _ _ position)).
  - lift mv (ArithmeticHereditaryNormalSetup.original_model _ _ cfg) ArithmeticCheckerFacts.model_rename.
  - pose proof (mv _ (and_left _ _ _ (and_right _ _ _ graphs))) as chosen.
    rewrite ArithmeticSelectedStampProgram.model_rename in chosen. exact chosen.
  - exact (and_left _ _ _ (and_right _ _ _ position)).
  - exact (later _ _ _ _ _ _ mv see).
Qed.

Local Abbreviation app := (binary TApp).
Local Abbreviation site := ArithmeticFusedOccurrenceCopyActiveLayer.location.
Local Abbreviation models := ArithmeticUniformStampObservers.models.
Local Abbreviation pars := ArithmeticUniformRankedNodes.pars.

(** Project the copied parent's prefix to its operand. The last row can be
    read at the projected child by equality of the application fields. *)
Theorem parent_prices G X Z P w I U D V C oh th a x l ux br T g h uf fee bl
  p n physical arg j fl xl cap xg xh
  (authorization : derives G (grant X Z P w I U D V C oh th))
  (child : derives G (reg X Z P w a x l ux br T g h))
  (bank : derives G (models p))
  (parent : track G p (a 4) (app uf ux) (app_stamp fee bl br)
                        n (app physical arg) (app_stamp j fl xl))
  (row : derives G (entry (pars p) cap n arg xl xg xh)) :
  derives G (And (Eq xg g) (Eq j fee)).
Proof.
  destruct parent as [[start finish] prefix].
  apply and_intro; [|exact (ArithmeticPairDeductions.first _ _ _ _ _
    (ArithmeticDevelopedOffsetInduction.same_label _ _ _ _ _ _ _ _ start finish prefix))].
  pose (children := ArithmeticDevelopedOffsetSpine.project _ _ _ _ _ _ _ _ _ _ _ bank start finish prefix).
  pose (first := ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ start).
  eapply (ArithmeticDevelopedOffsetChildren.open_children _ _ _ _ _ _ _ _ children).
  intros J f s more data.
  pose proof (and_left _ _ _ data) as raw. rewrite binary_rename in raw.
  pose proof (and_left _ _ _ (and_right _ _ _ data)) as mark.
  rewrite ArithmeticDevelopedPrefixedSpineFrame.tag_ren in mark.
  pose (arg_eq := ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
  pose (mark_eq := ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ mark)).
  pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))) as path.
  rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in path.
  pose proof (more _ row) as actual. unfold entry in actual. rewrite fact_rename in actual.
  assert (observed : derives J (entry (pars (ren f p)) (rn f cap) (rn f n) (s 1) (s 4) (rn f xg) (rn f xh))).
  { unfold entry. cbn [pars] in actual |- *.
    rewrite ArithmeticUniformStampObservers.rank_ren in actual.
    eapply ArithmeticFactTransport.transport; [|exact actual];
      repeat first [split|exact tt|apply eq_reflexivity|exact arg_eq|exact mark_eq]. }
  pose (field := ArithmeticRankedCompactRows.field J (pars (ren f p)) (rn f cap)
    (rn f n) (s 1) (s 4) (rn f xg) (rn f xh)).
  pose proof (more _ child) as registered. unfold reg in registered.
  rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren in registered.
  pose proof (more _ bank) as tables. rewrite ArithmeticUniformStampObservers.models_ren in tables.
  apply symmetry. eapply (at_depth J (ArithmeticSelectedStampWitness.ren f X) (rn f Z)
    (ArithmeticOffsetSubstitutionSetup.rename_parameters f P) (ren f w) (rn f I) (rn f U) (rn f D)
    (rn f V) (rn f C) (rn f oh) (rn f th) (ren f a) (rn f x) (rn f T) (rn f l) (rn f ux)
    (rn f br) (rn f g) (rn f h) (ren f p) (rn f n) (s 1) (s 4) (pars (ren f p)) (rn f cap) (rn f xg) (rn f xh)).
  - lift more authorization ArithmeticDevelopedFiringDecrease.facts_ren.
  - exact registered.
  - exact (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more first,
           (field 1 observed, field 2 observed, field 3 observed), path).
  - exact (and_left _ _ _ (and_right _ _ _ tables)).
  - exact observed.
Qed.

(** The copied parent records the fee and the copied right child's mark.
    Its offset prefix determines the right child's path to the site's prior row. *)
Theorem at_retained G X Z P w I U D V C oh th a x (o : nat -> term) uf ux bl br
  p Q cb pol s r v z physical arg j i fl xl cap fg fh xg xh k y mark price
  (authorization : derives G (grant X Z P w I U D V C oh th))
  (child : derives G (reg X Z P w a x (o 12) ux br (o 0) (o 3) (o 13)))
  (bank : derives G (models p))
  (parent : track G p (a 4) (app uf ux) (app_stamp (o 5) bl br)
                       (Succ (z 1)) (app physical arg) (app_stamp j fl xl))
  (location : site G Q p cb pol s r false v z physical arg j i fl xl cap fg fh xg xh k y mark price) :
  derives G (And (Eq xg (o 3)) (Eq j (o 5))).
Proof.
  destruct location as [_ _ _ _ row _ _ _].
  exact (parent_prices G X Z P w I U D V C oh th a x (o 12) ux br (o 0) (o 3) (o 13)
    uf (o 5) bl p (Succ (z 1)) physical arg j fl xl cap xg xh authorization child bank parent (and_left _ _ _ row)).
Qed.

(** A registered parent supplies the signed application and its two actual
    prices together, in the context where the original occurrence is opened. *)
Theorem from_parent G X Z P w I U D V C oh th a fn x T l u b g h
  p Q cb pol s r v z physical arg j i fl xl cap fg fh xg xh k y mark price H
  (authorization : derives G (grant X Z P w I U D V C oh th))
  (parent : derives G (reg X Z P w a (app fn x) l u b T g h))
  (bank : derives G (models p))
  (route : track G p (a 4) u b (Succ (z 1)) (app physical arg) (app_stamp j fl xl))
  (location : site G Q p cb pol s r false v z physical arg j i fl xl cap fg fh xg xh k y mark price)
  (use_prices : forall J f o, ext G J f ->
    derives J (ArithmeticOriginalApplicationOccurrences.origin (ArithmeticSelectedStampWitness.ren f X)
      (rn f (a 0)) (rn f (a 1)) (rn f fn) (rn f x) (rn f T) o) ->
    derives J (And (Eq (rn f xg) (o 3)) (Eq (rn f j) (o 5))) ->
    derives J (rename_formula f H)) : derives G H.
Proof.
  destruct location as [_ _ _ _ row _ _ _].
  eapply (ArithmeticDevelopedRegisteredChildren.at_source G X Z P w I U D V C oh th
    a fn x T l u b g h H authorization parent).
  intros J f o uf ux bl br more raw mark_eq signed children.
  pose (moved := ArithmeticDevelopedRegisteredChildren.track_ren _ _ _ _ _ _ _ _ _ _ more route).
  pose proof (ArithmeticDevelopedRegisteredChildren.track_source _ _ _ _ _ _ _ _ _ _ raw mark_eq moved) as history.
  rewrite binary_rename, ArithmeticDevelopedPrefixedSpineFrame.tag_ren in history.
  pose proof (more _ row) as rows. rewrite ArithmeticUniformStampObservers.row_ren in rows.
  apply (use_prices J f o more signed).
  eapply (parent_prices J (ArithmeticSelectedStampWitness.ren f X) (rn f Z)
    (ArithmeticOffsetSubstitutionSetup.rename_parameters f P) (ren f w)
    (rn f I) (rn f U) (rn f D) (rn f V) (rn f C) (rn f oh) (rn f th)
    (ren f a) (rn f x) (o 12) ux br (o 0) (o 3) (o 13) uf (o 5) bl (ren f p)
    (rn f (Succ (z 1))) (rn f physical) (rn f arg) (rn f j) (rn f fl) (rn f xl)
    (rn f cap) (rn f xg) (rn f xh)).
  - lift more authorization ArithmeticDevelopedFiringDecrease.facts_ren.
  - exact (and_right _ _ _ children).
  - lift more bank ArithmeticUniformStampObservers.models_ren.
  - exact history.
  - exact (and_left _ _ _ rows).
Qed.
End ArithmeticDevelopedRegisteredCopiedGrade.
Print Assumptions ArithmeticDevelopedRegisteredCopiedGrade.at_depth.
Print Assumptions ArithmeticDevelopedRegisteredCopiedGrade.parent_prices.
Print Assumptions ArithmeticDevelopedRegisteredCopiedGrade.at_retained.
Print Assumptions ArithmeticDevelopedRegisteredCopiedGrade.from_parent.
