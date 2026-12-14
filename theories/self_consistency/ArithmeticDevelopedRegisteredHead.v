(** Locate the substituted operand on the left spine of an indexed application
    that eventually returns a lambda. Its signed source supplies the head
    declaration. The physical history rules out an untouched variable head. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import
  EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
  ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallBounds
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup
  ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpinePrefix
  ArithmeticFusedOccurrenceCopySpinePrefixOperators ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedOccurrenceCopySpineCaller
  ArithmeticFusedOccurrenceCopySpineNeutralSource ArithmeticJointBetaInputs ArithmeticFusedOccurrenceCopySpineDemand
  ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMarkTable
  ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent
  ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks ArithmeticDevelopedFiringDecrease
  ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedInertPath ArithmeticDevelopedQueryPath
  ArithmeticDevelopedPathInvariant ArithmeticDevelopedOffsetContractum ArithmeticFusedOccurrenceCopyTree
  ArithmeticLiftedPassRows ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyHead
  ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
  ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOriginalApplicationOccurrences
  ArithmeticDevelopedFiringOrigin ArithmeticDevelopedApplicationOrigin
  ArithmeticDevelopedRigidReturn ArithmeticFusedOccurrenceCopyRigid ArithmeticTreeCodes
  ArithmeticDevelopedSourceDecode ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedOperandLookup
  ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticUniformSweepSite
  ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticRankedCompactRows ArithmeticRankedRedexCases
  ArithmeticDevelopedFiringBudget ArithmeticTypedProductGrades ArithmeticOffsetSubstitutionSetup ArithmeticClauseAssignments.
Module ArithmeticDevelopedRegisteredHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation rr := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation app := (binary TApp).
Local Abbreviation spine := ArithmeticFusedOccurrenceCopySpinePrefix.prefix.
Local Abbreviation inert := ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation reg := ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation box := ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation models := ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation bounds := ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation vertex := ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation graph := ArithmeticDevelopedQueryPath.path.
Local Abbreviation carrier := ArithmeticFusedOccurrenceCopySpineDemand.carrier.

Local Lemma from_declaration G X n E B f copied cb cut operand
  (source : derives G (ArithmeticFusedOccurrenceCopySpineDeclaration.found X n E B f))
  (machine : derives G (models cb))
  (copy : derives G (ArithmeticOccurrenceCopyDescent.subterm cb cut operand f copied))
  (old : derives G (Le f B)) (new : derives G (Le copied B)) :
  derives G (Or (inert B copied) (And (Le operand B) (spine B operand copied))).
Proof.
  eapply ArithmeticFusedOccurrenceCopySpineDeclaration.open_found; [exact source|].
  intros J g v T more head.
  pose (decl := and_right _ _ _ (and_right _ _ _ head)).
  eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact decl].
  unfold ArithmeticQuantifierBlocks.raise. pose (j := fun k => 2+k).
  match goal with |- derives (?assumption0 :: ?ctx) _ =>
    pose (here0 := here ctx assumption0);
    pose (next := ArithmeticSourceModelWitnesses.under_block 2 J
      (ArithmeticHereditaryNormalSetup.normal_bound (ArithmeticSelectedStampWitness.obs (ArithmeticSelectedStampWitness.ren g X))) assumption0)
  end.
  pose (eq0 := and_left _ _ _ here0).
  pose proof (next _ (and_left _ _ _ (and_right _ _ _ head))) as route.
  rewrite ArithmeticFusedOccurrenceCopySpinePrefix.prefix_ren in route.
  pose (variable := ArithmeticFusedOccurrenceCopySpineCaller.head_change _ _ _ _ _ eq0 route).
  pose proof (more _ machine) as m. rewrite ArithmeticOccurrenceCopyDescent.models_ren in m.
  pose proof (next _ m) as m2. rewrite ArithmeticOccurrenceCopyDescent.models_ren in m2.
  pose proof (more _ copy) as c. unfold ArithmeticOccurrenceCopyDescent.subterm in c.
  rewrite ArithmeticCheckerFacts.fact_rename in c. pose proof (next _ c) as c2. rewrite ArithmeticCheckerFacts.fact_rename in c2.
  pose (cases := ArithmeticFusedOccurrenceCopySpinePrefixOperators.track _
    (rn j (rn g B)) (rn j (rn g (cb 0))) (rn j (rn g (cb 1))) (rn j (rn g cut))
    (rn j (rn g operand)) (Var 1) (rn j (rn g f)) (rn j (rn g copied))
    (and_left _ _ _ m2) variable (left_equality _ _ _ _ eq0 (next _ (and_left _ _ _ head)))
    (next _ (more _ old)) (next _ (more _ new)) c2).
  cbn [rename_formula]. rewrite !ArithmeticFusedOccurrenceCopySpineClosed.inert_ren, !ArithmeticFusedOccurrenceCopySpinePrefix.prefix_ren.
  eapply or_elim; [exact cases|apply or_left,here|apply or_right; eapply and_right; apply here].
Qed.
(** The common bound accommodates the signed source and the physical
    observer even when the two checkers use different capacities. *)
Theorem at_firing G X Z P w Q U D V T oh th a f x C lab copied arg stamp g h p q n t l u b
  (grant : derives G (ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
  (parent : derives G (reg X Z P w a (app f x) lab (app copied arg) stamp C g h))
  (ready : derives G (ArithmeticLiftedPassStorage.ready p q))
  (start : bounds G p (a 4) (app copied arg) stamp) (stop : bounds G p n t l)
  (walk : derives G (graph p (vertex (a 4) (app copied arg) stamp) (vertex n t l)))
  (step : derives G (ArithmeticLiftedPassRows.edge p n t l u b))
  (lambda : derives G (ArithmeticFusedOccurrenceCopyHead.shape true u)) :
  let B := Add (carrier p) f in
  derives G (And (Le (a 5) B) (spine B (a 5) copied)).
Proof.
  pose (B := Add (carrier p) f).
  pose (wide := ArithmeticAdditionCancellation.extend_right G (carrier p) f).
  pose (whole := transitive _ _ _ _ (snd (fst start))
    (transitive _ _ _ _ (ArithmeticLiftedPassRows.rank_room G p) wide)).
  pose (small := transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
    (ArithmeticBinaryConstructors.first_bound G TApp copied arg)) whole).
  pose (old := ArithmeticDigitBounds.extend_left G (carrier p) f).
  pose (out := ArithmeticDevelopedInertPath.excludes G p q B (a 4) (app copied arg) stamp
    n t l u b ready wide start stop walk step lambda).
  assert (changed : derives G (Not (inert B copied))).
  { apply imp_intro. eapply imp_elim; [apply under; exact out|].
    apply ArithmeticFusedOccurrenceCopySpineClosed.application; [apply under; exact whole|apply here]. }
  eapply (ArithmeticDevelopedRegisteredChildren.at_source G X Z P w Q U D V T oh th a f x C lab
    (app copied arg) stamp g h _ grant parent).
  intros J k o uf ux bl br more raw mark signed children.
  pose proof (more _ grant) as auth. rewrite ArithmeticDevelopedFiringDecrease.facts_ren in auth.
  pose (Y := ArithmeticSelectedStampWitness.ren k X).
  pose (cfg := ArithmeticHereditaryNormalSetup.conditions (ArithmeticSelectedStampWitness.obs Y)).
  assert (valid : derives J cfg) by ea_project auth.
  assert (tab : derives J (ArithmeticFusedSelectedTypedMarkTable.model Y (rn k Z))) by ea_project auth.
  assert (banks : derives J (ArithmeticDevelopedSourceChecks.models Y (rr k w))) by ea_project auth.
  pose (op := and_left _ _ _ children).
  pose (source := and_left _ _ _ (and_right _ _ _ op)).
  pose (non := ArithmeticJointBetaInputs.source_not_lambda J (ArithmeticSelectedStampWitness.obs Y)
    (rn k (a 0)) (rn k f) (rn k x) valid (and_left _ _ _ (and_left _ _ _ signed))).
  pose (declared := ArithmeticFusedOccurrenceCopySpineNeutralSource.declared_checked J Y (rn k Z)
    (rn k (a 0)) (rn k (a 1)) (rn k f) (o 0) (o 1) (o 10) (rn k B) valid tab source (more _ old) non).
  rewrite ArithmeticBinaryConstructors.binary_rename in raw.
  pose (eq0 := ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ raw).
  pose (act := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ op))))).
  assert (copy : derives J (ArithmeticOccurrenceCopyDescent.subterm (box (rr k w)) (rn k (a 3))
    (rn k (a 5)) (rn k f) (rn k copied))).
  { eapply ArithmeticFactTransport.transport; [|exact act].
    repeat first [split|exact tt|apply eq_reflexivity|apply symmetry; exact eq0]. }
  pose (cases := from_declaration J Y (rn k (a 0)) (rn k (a 1)) (rn k B) (rn k f) (rn k copied)
    (box (rr k w)) (rn k (a 3)) (rn k (a 5)) declared (and_right _ _ _ (and_right _ _ _ banks)) copy
    (more _ old) (more _ small)).
  change (derives J (rename_formula k (And (Le (a 5) B) (spine B (a 5) copied)))).
  cbn [rename_formula]. rewrite ArithmeticFusedOccurrenceCopySpinePrefix.prefix_ren.
  eapply or_elim; [exact cases|apply false_elim|apply here].
  eapply imp_elim; [apply under; pose proof (more _ changed) as no;
    unfold Not in no; cbn [rename_formula] in no; rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren in no; exact no|apply here].
Qed.
(** The original indexed row can name a variable, an application or another
    constructor. Its product typing and the observed firing identify the
    replacement inside the copied root without a premise about that shape. *)
Theorem at_index G X Z P w Q U D V T oh th p q z n t l u b i j
  (auth : derives G (ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
  (point : derives G (ArithmeticDevelopedFiringOrigin.point X Z P w p (vertex n t l) i j z))
  (ready : derives G (ArithmeticLiftedPassStorage.ready p q)) (stop : bounds G p n t l)
  (application : derives G (ArithmeticFusedOccurrenceCopyHead.shape false t))
  (step : derives G (ArithmeticLiftedPassRows.edge p n t l u b))
  (lambda : derives G (ArithmeticFusedOccurrenceCopyHead.shape true u)) :
  let B := Add (carrier p) (z 6) in
  derives G (And (Le (z 5) B) (spine B (z 5) (z 8))).
Proof.
  pose (B := Add (carrier p) (z 6)).
  pose (wide := ArithmeticAdditionCancellation.extend_right G (carrier p) (z 6)).
  pose (old := ArithmeticDigitBounds.extend_left G (carrier p) (z 6)).
  pose (original := and_left _ _ _ (and_right _ _ _ (and_left _ _ _ point))).
  pose (range := and_left _ _ _ (and_right _ _ _ point)).
  pose (walk := and_right _ _ _ (and_right _ _ _ point)).
  assert (start : bounds G p (z 4) (z 8) (z 9)) by
    (repeat split; unfold ArithmeticDevelopedFiringOrigin.limits in range; ea_project range).
  pose (initial := ArithmeticDevelopedApplicationOrigin.reflect _ _ _ _ _ _ _ _ _ ready start stop walk application).
  assert (flat : derives G (Not (ArithmeticFusedOccurrenceCopyHead.shape true (z 8)))).
  { eapply (ArithmeticDevelopedApplicationOrigin.open_app G (z 8) _ initial).
    intros J f fn x more same. unfold Not; cbn [rename_formula]; rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
    exact (ArithmeticDevelopedRigidReturn.not_lambda J TApp (ArithmeticTreeCodes.pair_term fn x)
      (rn f (z 8)) ltac:(discriminate) same). }
  assert (valid : derives G (ArithmeticHereditaryNormalSetup.conditions (ArithmeticSelectedStampWitness.obs X))) by ea_project auth.
  assert (tab : derives G (ArithmeticFusedSelectedTypedMarkTable.model X Z)) by ea_project auth.
  assert (banks : derives G (ArithmeticDevelopedSourceChecks.models X w)) by ea_project auth.
  pose (machine := and_right _ _ _ (and_right _ _ _ banks)).
  pose (copy := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ original)))).
  assert (non : derives G (Not (ArithmeticFusedOccurrenceCopyHead.shape true (z 6)))).
  { apply imp_intro. eapply imp_elim; [apply under; exact flat|].
    eapply ArithmeticFusedOccurrenceCopyRigid.body_lambda; [apply under; exact machine|apply under; exact copy|apply here]. }
  pose (declared := ArithmeticFusedOccurrenceCopySpineNeutralSource.declared_checked G X Z (z 0) (z 1)
    (z 6) (z 10) (z 11) (z 7) B valid tab (and_left _ _ _ (and_right _ _ _ original)) old non).
  pose (bound := transitive _ _ _ _ (snd (fst start)) (transitive _ _ _ _ (ArithmeticLiftedPassRows.rank_room G p) wide)).
  pose (cases := from_declaration G X (z 0) (z 1) B (z 6) (z 8) (box w) (z 3) (z 5)
    declared machine (and_left _ _ _ copy) old bound).
  pose (exclude := ArithmeticDevelopedInertPath.excludes G p q B (z 4) (z 8) (z 9) n t l u b
    ready wide start stop walk step lambda).
  eapply or_elim; [exact cases|apply false_elim; eapply imp_elim; [apply under; exact exclude|apply here]|apply here].
Qed.
(** At the actual source query the original table supplies one bounded
    witness for both the replacement's position and the descent in grade. *)
Theorem at_issue G X Z P w base Q U D V T oh th p q d n fn x mark u b g h i j result
  (eta := ArithmeticFusedSelectedQueryPolicy.env p)
  (Y := ArithmeticSelectedStampWitness.sub eta X)
  (Z0 := subst_term eta Z) (P0 := ArithmeticOffsetSubstitutionSetup.subst_parameters eta P)
  (ww := ArithmeticSuperdevelopmentSubstitutionInduction.sub eta w)
  (gate : derives G (ArithmeticUniformSweepSite.allowed
    (ArithmeticDevelopedSourcePolicy.permission X Z P w base Q U D V T oh th) p q))
  (bank : derives G (ArithmeticUniformStampObservers.models p))
  (ready : derives G (ArithmeticLiftedPassStorage.ready p q))
  (step : derives G (ArithmeticLiftedPassRows.edge p n (app fn x) mark u b))
  (row : derives G (ArithmeticRankedRedexCases.entry (ArithmeticUniformRankedNodes.pars p)
    d n (app fn x) mark g h))
  (lambda : derives G (ArithmeticFusedOccurrenceCopyHead.shape true u))
  (asked : derives G (ArithmeticFusedOccurrenceCopyRequests.key
    (ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)
    true p n (app fn x) mark i j))
  (use : forall J f z, ArithmeticSourceModelWitnesses.extends G J f ->
    (forall k, k < 18 -> derives J (Le (z k) (rn f (ArithmeticFusedSelectedQuerySource.width Y ww)))) ->
    derives J (ArithmeticDevelopedFiringOrigin.point (ArithmeticSelectedStampWitness.ren f Y) (rn f Z0)
      (ArithmeticOffsetSubstitutionSetup.rename_parameters f P0) (rr f ww) (rr f p)
      (vertex (rn f n) (rn f (app fn x)) (rn f mark)) (rn f i) (rn f j) z) ->
    derives J (And (Le (z 16) (rn f (ww 7))) (ArithmeticTypedProductGrades.bounds (rn f i) (rn f j) (rn f (ww 7)))) ->
    let B := Add (carrier (rr f p)) (z 6) in
    derives J (And (Le (z 5) B) (spine B (z 5) (z 8))) -> derives J (rename_formula f result)) :
  derives G result.
Proof.
  pose (paid := ArithmeticDevelopedSourceDecode.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ gate).
  pose (auth := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ paid))).
  pose (flat := ArithmeticDevelopedRigidReturn.not_lambda G TApp (ArithmeticTreeCodes.pair_term fn x)
    (app fn x) ltac:(discriminate) (eq_reflexivity _ _)).
  pose (app0 := ArithmeticFusedOccurrenceCopyHead.shape_at G false (app fn x) fn x (eq_reflexivity _ _)).
  pose (root := ArithmeticDevelopedFiringOrigin.at_return G X Z P w base Q U D V T oh th
    p q d n (app fn x) mark u b g h i j gate ready step row flat lambda asked).
  pose (width := ArithmeticFusedSelectedQuerySource.width Y ww).
  eapply (ArithmeticBoundedQuantifierBlocks.eliminate 18 width); [|exact root].
  unfold ArithmeticQuantifierBlocks.raise.
  pose (f := fun k => 18+k).
  match goal with |- derives (?A :: ?ctx) _ =>
    pose (J := A :: ctx); pose (mv := ArithmeticSourceModelWitnesses.under_block 18 G width A);
    pose (hit := here ctx A)
  end.
  assert (pt : derives J (ArithmeticDevelopedFiringOrigin.point (ArithmeticSelectedStampWitness.ren f Y)
    (rn f Z0) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P0) (rr f ww) (rr f p)
    (vertex (rn f n) (rn f (app fn x)) (rn f mark)) (rn f i) (rn f j) Var)).
  { rewrite <- ArithmeticFusedOccurrenceCopyTree.key_ren. exact hit. }
  pose proof (mv _ auth) as grant. rewrite ArithmeticDevelopedFiringDecrease.facts_ren in grant.
  pose proof (mv _ ready) as pass. rewrite ArithmeticLiftedPassStorage.ready_ren in pass.
  pose proof (mv _ step) as op. rewrite ArithmeticLiftedPassInvariant.graph_ren in op.
  pose proof (mv _ lambda) as lam. rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in lam.
  pose proof (mv _ app0) as application. rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in application.
  pose (field := ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p) d n (app fn x) mark g h).
  pose (fit := ArithmeticDevelopedOffsetContractum.move_bounds G p n (app fn x) mark J f mv
    (pair (pair (field 1 row) (field 2 row)) (field 3 row))).
  apply (use J f Var mv); [intros k small; apply under, ArithmeticClauseAssignments.variable_bound; exact small|exact pt| |].
  - eapply (ArithmeticDevelopedFiringBudget.at_origin J (ArithmeticSelectedStampWitness.ren f Y) (rn f Z0)
      (ArithmeticOffsetSubstitutionSetup.rename_parameters f P0) (rr f ww) (rn f (subst_term eta Q))
      (rn f (subst_term eta U)) (rn f (subst_term eta D)) (rn f (subst_term eta V)) (rn f (subst_term eta T))
      (rn f (subst_term eta oh)) (rn f (subst_term eta th)) (rr f p) (rr f q) Var (rn f n) (rn f (app fn x))
      (rn f mark) (rn f u) (rn f b) (rn f i) (rn f j)); [exact grant|exact pt|
      lift mv bank ArithmeticUniformStampObservers.models_ren|exact pass|exact op|exact fit|exact application| |exact lam].
    pose proof (mv _ flat) as no. unfold Not in no; cbn [rename_formula] in no.
    rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no. exact no.
  - eapply (at_index J (ArithmeticSelectedStampWitness.ren f Y) (rn f Z0)
      (ArithmeticOffsetSubstitutionSetup.rename_parameters f P0) (rr f ww) (rn f (subst_term eta Q))
      (rn f (subst_term eta U)) (rn f (subst_term eta D)) (rn f (subst_term eta V)) (rn f (subst_term eta T))
      (rn f (subst_term eta oh)) (rn f (subst_term eta th)) (rr f p) (rr f q) Var (rn f n) (rn f (app fn x))
      (rn f mark) (rn f u) (rn f b) (rn f i) (rn f j)); [exact grant|exact pt|exact pass|exact fit|exact application|exact op|exact lam].
Qed.
End ArithmeticDevelopedRegisteredHead.
Print Assumptions ArithmeticDevelopedRegisteredHead.at_firing.
Print Assumptions ArithmeticDevelopedRegisteredHead.at_index.
Print Assumptions ArithmeticDevelopedRegisteredHead.at_issue.
