(** Follow the proper right child of a registered application through the
    actual parent history. A root beta can replace that child. The exception
    records such a change together with its physical suffix. *)
From PTSrk.SelfConsistency Require Import
  EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
  ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness
  ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRegisteredHead ArithmeticDevelopedSelectedCrossingInduction
  ArithmeticDevelopedSourcePolicy ArithmeticDevelopedQueryPath ArithmeticDevelopedPathInvariant
  ArithmeticDevelopedRegisteredSubject ArithmeticFusedOccurrenceCopyTree ArithmeticDevelopedOffsetContractum
  ArithmeticDevelopedPrefixedSpineFrame ArithmeticRankedRedexProgram ArithmeticLiftedPassAgreementEffects ArithmeticLiftedPassStorage
  ArithmeticLiftedPassConstructors ArithmeticUniformStampObservers ArithmeticOffsetSubstitutionSetup
  ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction
  ArithmeticDevelopedFiringApplication ArithmeticDevelopedFiringOrigin ArithmeticDevelopedApplicationOrigin
  ArithmeticDevelopedFiringDecrease ArithmeticFusedSelectedIndexedQuery ArithmeticFusedOccurrenceCopyHead
  ArithmeticDevelopedRigidReturn ArithmeticTreeCodes ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant
  ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedOperandLookup
  ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests ArithmeticUniformSweepSite
  ArithmeticUniformRankedNodes ArithmeticRankedRedexCases ArithmeticRankedCompactRows
  ArithmeticFusedOccurrenceCopySpinePrefix ArithmeticFusedOccurrenceCopySpineDemand ArithmeticTypedProductGrades
  ArithmeticDevelopedSourceDecode ArithmeticDevelopedDeclarationGate ArithmeticDevelopedRegisteredBeta
  ArithmeticFusedOccurrenceCopyPolicy ArithmeticDevelopedRegisteredPrices ArithmeticUniformSweepProvenance
  ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply ArithmeticUniformSweepBeta.
Module ArithmeticDevelopedRegisteredRoute.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction
  EAProofTactics.TransportLift.
Local Abbreviation rn := rename_term.
Local Abbreviation rx := ArithmeticSelectedStampWitness.ren.
Local Abbreviation rp := ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation app := (binary TApp).
Local Abbreviation tag := ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation code := ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation path := ArithmeticDevelopedQueryPath.path.
Local Abbreviation bounds := ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation reg := ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation grant := ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation bank := ArithmeticUniformStampObservers.models.
Local Abbreviation grid := ArithmeticLiftedPassStorage.fields.
Local Abbreviation valid p := (ArithmeticLiftedPassAgreementEffects.valid (grid p)).

Definition right_origin p n f x fee l b m F arg g L B :=
  Or (path p (code n x b) (code m arg B))
     (ArithmeticDevelopedSelectedCrossingInduction.other p (code n (app f x) (tag fee l b))
       (code n x b) (code m (app F arg) (tag g L B))).

Local Lemma grid_ren p k : rename_formula k (valid p) = valid (ren k p).
Proof.
  rewrite ArithmeticLiftedPassAgreementEffects.valid_ren.
  unfold ArithmeticLiftedPassAgreementEffects.valid, ArithmeticLiftedPassConstructors.tables, ren, grid.
  cbn [ArithmeticLiftedPassStorage.fields].
  rewrite ArithmeticLiftedPassStorage.size_ren, ArithmeticLiftedPassStorage.bound_ren. reflexivity.
Qed.

Local Lemma rebase G p x y dst (same : derives G (Eq x y)) (route : derives G (path p x dst)) :
  derives G (path p y dst).
Proof.
  pose (cast := eq_subst G x y (path (ren S p) (Var 0) (shift_term dst)) same).
  unfold inst in cast. rewrite !ArithmeticDevelopedQueryPath.path_sub, !instantiate_shift_term in cast.
  match type of cast with derives _ (path ?p1 _ _) -> derives _ (path ?p2 _ _) =>
    rewrite (ArithmeticDevelopedQueryPath.path_ext p1 p _ _ (fun i => instantiate_shift_term _ _)),
      (ArithmeticDevelopedQueryPath.path_ext p2 p _ _ (fun i => instantiate_shift_term _ _)) in cast
  end. exact (cast route).
Qed.

Definition children G X Z P w a fn x T u b p m F arg fee L B result :=
  forall J k o uf ux bl br, mv G J k ->
    derives J (Eq (rn k u) (app uf ux)) -> derives J (Eq (rn k b) (tag (o 5) bl br)) ->
    derives J (ArithmeticOriginalApplicationOccurrences.origin (rx k X) (rn k (a 0)) (rn k (a 1))
      (rn k fn) (rn k x) (rn k T) o) ->
    derives J (And (reg (rx k X) (rn k Z) (rp k P) (ren k w) (ren k a) (rn k fn) (o 10) uf bl
                        (binary TPi (o 0) (o 1)) (o 9) (o 11))
                   (reg (rx k X) (rn k Z) (rp k P) (ren k w) (ren k a) (rn k x) (o 12) ux br
                        (o 0) (o 3) (o 13))) ->
    derives J (right_origin (ren k p) (rn k (a 4)) uf ux (o 5) bl br
      (rn k m) (rn k F) (rn k arg) (rn k fee) (rn k L) (rn k B)) ->
    derives J (rename_formula k result).

Theorem from_parent G X Z P w I U D V C oh th a fn x T l u b g h p m F arg fee L B result
  (auth : derives G (grant X Z P w I U D V C oh th))
  (parent : derives G (reg X Z P w a (app fn x) l u b T g h))
  (model : derives G (bank p)) (machine : derives G (valid p))
  (start : bounds G p (a 4) u b) (stop : bounds G p m (app F arg) (tag fee L B))
  (history : derives G (path p (code (a 4) u b) (code m (app F arg) (tag fee L B))))
  (use : children G X Z P w a fn x T u b p m F arg fee L B result) : derives G result.
Proof.
  eapply (ArithmeticDevelopedRegisteredChildren.at_source G X Z P w I U D V C oh th
    a fn x T l u b g h result auth parent).
  intros J k o uf ux bl br more raw stamp signed children. apply (use J k o uf ux bl br more raw stamp signed children).
  pose proof (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more start) as first.
  pose proof (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more stop) as last.
  rewrite ArithmeticBinaryConstructors.binary_rename, ArithmeticDevelopedPrefixedSpineFrame.tag_ren in last.
  pose proof (more _ history) as route. rewrite ArithmeticDevelopedQueryPath.path_ren, !ArithmeticFusedOccurrenceCopyTree.key_ren,
    ?ArithmeticBinaryConstructors.binary_rename, ?ArithmeticDevelopedPrefixedSpineFrame.tag_ren in route.
  pose (name := ArithmeticDevelopedRegisteredSubject.key_equal J (rn k (a 4)) _ _ _ _ raw stamp).
  destruct first as [[depth term0] mark].
  eapply (ArithmeticDevelopedSelectedCrossingInduction.at_application J (ren k p) (rn k (a 4))
    uf ux (o 5) bl br (rn k m) (rn k F) (rn k arg) (rn k fee) (rn k L) (rn k B)).
  - lift more model ArithmeticUniformStampObservers.models_ren.
  - lift more machine grid_ren.
  - exact (pair (pair depth (left_equality _ _ _ _ raw term0)) (left_equality _ _ _ _ stamp mark)).
  - exact last.
  - exact (rebase _ _ _ _ _ name route).
Qed.
(** A key decoded at a real returning application supplies the original
    source registration. Its raw source need not be named by the caller. *)
Definition original_children G X Z P w p (z : nat -> term) n F arg fee L B result := forall J k fn x, mv G J k -> derives J (Eq (rn k (z 6)) (app fn x)) ->
    children J (rx k X) (rn k Z) (rp k P) (ren k w) (ren k z) fn x (binary TPi (rn k (z 10)) (rn k (z 11)))
      (rn k (z 8)) (rn k (z 9)) (ren k p) (rn k n) (rn k F) (rn k arg) (rn k fee) (rn k L) (rn k B) (rename_formula k result).

Theorem at_point G X Z P w I U D V T oh th p q z n F arg fee L B u b i j result
  (auth : derives G (grant X Z P w I U D V T oh th))
  (point : derives G (ArithmeticDevelopedFiringOrigin.point X Z P w p
    (code n (app F arg) (tag fee L B)) i j z))
  (model : derives G (bank p)) (machine : derives G (valid p))
  (ready : derives G (ArithmeticLiftedPassStorage.ready p q))
  (stop : bounds G p n (app F arg) (tag fee L B))
  (step : derives G (ArithmeticLiftedPassRows.edge p n (app F arg) (tag fee L B) u b))
  (lambda : derives G (ArithmeticFusedOccurrenceCopyHead.shape true u))
  (use : original_children G X Z P w p z n F arg fee L B result) :
  derives G result.
Proof.
  pose (root := and_left _ _ _ (and_right _ _ _ (and_left _ _ _ point))).
  pose (limits := and_left _ _ _ (and_right _ _ _ point)).
  pose (route := and_right _ _ _ (and_right _ _ _ point)).
  assert (first : bounds G p (z 4) (z 8) (z 9)) by
    (repeat split; unfold ArithmeticDevelopedFiringOrigin.limits in limits; ea_project limits).
  pose (app0 := ArithmeticFusedOccurrenceCopyHead.shape_at G false (app F arg) F arg (eq_reflexivity _ _)).
  pose (flat := ArithmeticDevelopedRigidReturn.not_lambda G TApp (ArithmeticTreeCodes.pair_term F arg)
    (app F arg) ltac:(discriminate) (eq_reflexivity _ _)).
  pose (original := ArithmeticDevelopedFiringApplication.source G X Z P w I U D V T oh th p q z
    n (app F arg) (tag fee L B) u b i j auth point model ready step stop app0 flat lambda).
  eapply (ArithmeticDevelopedApplicationOrigin.open_app G (z 6) _ original).
  intros J k fn x more subject.
  pose proof (more _ root) as reg0. rewrite ArithmeticFusedSelectedIndexedQuery.contents_ren,
    ArithmeticBinaryConstructors.binary_rename in reg0.
  pose (parent := ArithmeticDevelopedRegisteredSubject.subject_at J (rx k X) (rn k Z) (rp k P)
    (ren k w) (ren k z) _ _ _ _ _ _ _ _ subject reg0).
  pose proof (more _ route) as path0. rewrite ArithmeticDevelopedQueryPath.path_ren, !ArithmeticFusedOccurrenceCopyTree.key_ren,
    ?ArithmeticBinaryConstructors.binary_rename, ?ArithmeticDevelopedPrefixedSpineFrame.tag_ren in path0.
  pose proof (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more stop) as last.
  rewrite ArithmeticBinaryConstructors.binary_rename, ArithmeticDevelopedPrefixedSpineFrame.tag_ren in last.
  eapply (from_parent J (rx k X) (rn k Z) (rp k P) (ren k w) (rn k I) (rn k U) (rn k D)
    (rn k V) (rn k T) (rn k oh) (rn k th) (ren k z) fn x _ _ _ _ _ _ (ren k p)
    (rn k n) (rn k F) (rn k arg) (rn k fee) (rn k L) (rn k B)).
  - lift more auth ArithmeticDevelopedFiringDecrease.facts_ren.
  - exact parent.
  - lift more model ArithmeticUniformStampObservers.models_ren.
  - lift more machine grid_ren.
  - exact (ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more first).
  - exact last.
  - exact path0.
  - exact (use J k fn x more subject).
Qed.
Definition at_origin G Y Z0 P0 ww p n F arg fee L B i j result :=
  forall J k z, mv G J k ->
    (forall t, t < 18 -> derives J (Le (z t) (rn k (ArithmeticFusedSelectedQuerySource.width Y ww)))) ->
    derives J (ArithmeticDevelopedFiringOrigin.point (rx k Y) (rn k Z0) (rp k P0) (ren k ww)
      (ren k p) (code (rn k n) (app (rn k F) (rn k arg)) (tag (rn k fee) (rn k L) (rn k B))) (rn k i) (rn k j) z) ->
    derives J (And (Le (z 16) (rn k (ww 7))) (ArithmeticTypedProductGrades.bounds (rn k i) (rn k j) (rn k (ww 7)))) ->
    let bound := Add (ArithmeticFusedOccurrenceCopySpineDemand.carrier (ren k p)) (z 6) in
    derives J (And (Le (z 5) bound) (ArithmeticFusedOccurrenceCopySpinePrefix.prefix bound (z 5) (z 8))) ->
    original_children J (rx k Y) (rn k Z0) (rp k P0) (ren k ww) (ren k p) z
      (rn k n) (rn k F) (rn k arg) (rn k fee) (rn k L) (rn k B) (rename_formula k result).

(** Start at the physical query issued by the source policy. The same
    registered parent supplies the original grade bound and both signed
    children. A replacing beta is recorded on this very parent history. *)
Theorem at_issue G X Z P w base I U D V T oh th p q d n F arg fee L B u b g h i j result
  (eta := ArithmeticFusedSelectedQueryPolicy.env p) (Y := ArithmeticSelectedStampWitness.sub eta X)
  (Z0 := subst_term eta Z) (P0 := ArithmeticOffsetSubstitutionSetup.subst_parameters eta P) (ww := sub eta w)
  (allow : derives G (ArithmeticUniformSweepSite.allowed
    (ArithmeticDevelopedSourcePolicy.permission X Z P w base I U D V T oh th) p q))
  (model : derives G (bank p)) (machine : derives G (valid p))
  (ready : derives G (ArithmeticLiftedPassStorage.ready p q))
  (step : derives G (ArithmeticLiftedPassRows.edge p n (app F arg) (tag fee L B) u b))
  (row : derives G (ArithmeticRankedRedexCases.entry (ArithmeticUniformRankedNodes.pars p)
    d n (app F arg) (tag fee L B) g h))
  (lambda : derives G (ArithmeticFusedOccurrenceCopyHead.shape true u))
  (query : derives G (ArithmeticFusedOccurrenceCopyRequests.key
    (ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)
    true p n (app F arg) (tag fee L B) i j))
  (use : at_origin G Y Z0 P0 ww p n F arg fee L B i j result) :
  derives G result.
Proof.
  pose (paid := ArithmeticDevelopedSourceDecode.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allow).
  pose (auth := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ paid))).
  pose (field := ArithmeticRankedCompactRows.field G (ArithmeticUniformRankedNodes.pars p) d n (app F arg) (tag fee L B) g h).
  eapply (ArithmeticDevelopedRegisteredHead.at_issue G X Z P w base I U D V T oh th p q d n F arg
    (tag fee L B) u b g h i j result allow model ready step row lambda query).
  intros J k z more small point grade bound head.
  rewrite ArithmeticBinaryConstructors.binary_rename, ArithmeticDevelopedPrefixedSpineFrame.tag_ren in point.
  pose proof (more _ step) as fired. rewrite ArithmeticLiftedPassInvariant.graph_ren,
    ArithmeticBinaryConstructors.binary_rename, ArithmeticDevelopedPrefixedSpineFrame.tag_ren in fired.
  pose proof (ArithmeticDevelopedOffsetContractum.move_bounds G p n (app F arg) (tag fee L B) J k more
    (pair (pair (field 1 row) (field 2 row)) (field 3 row))) as stop.
  rewrite ArithmeticBinaryConstructors.binary_rename, ArithmeticDevelopedPrefixedSpineFrame.tag_ren in stop.
  eapply (at_point J (rx k Y) (rn k Z0) (rp k P0) (ren k ww) (rn k (subst_term eta I))
    (rn k (subst_term eta U)) (rn k (subst_term eta D)) (rn k (subst_term eta V)) (rn k (subst_term eta T))
    (rn k (subst_term eta oh)) (rn k (subst_term eta th)) (ren k p) (ren k q) z (rn k n)
    (rn k F) (rn k arg) (rn k fee) (rn k L) (rn k B) (rn k u) (rn k b) (rn k i) (rn k j)).
  - lift more auth ArithmeticDevelopedFiringDecrease.facts_ren.
  - exact point.
  - lift more model ArithmeticUniformStampObservers.models_ren.
  - lift more machine grid_ren.
  - lift more ready ArithmeticLiftedPassStorage.ready_ren.
  - exact stop.
  - exact fired.
  - lift more lambda ArithmeticFusedOccurrenceCopyHead.shape_ren.
  - exact (use J k z more small point grade head).
Qed.
(** The original clocked source supplies the registration permission, physical
    graph, ranked parent and checker tables used by [at_issue]. *)
Theorem at_launch G Q X Z P w base I U D V T oh th p q d old s r L C a h i j result
  (pol := ArithmeticDevelopedDeclarationGate.permit X Z P w base I U D V T oh th)
  (A := ArithmeticFusedOccurrenceCopyPolicy.observed (ArithmeticFusedOccurrenceCopyShiftQuery.motive Q) pol)
  (eta := ArithmeticFusedSelectedQueryPolicy.env p)
  (site : ArithmeticUniformSweepSite.site G A p q d (ArithmeticRankedRedexProgram.Application old) s (r 9))
  (edges : derives G (ArithmeticUniformSweepProvenance.call_edges q old s r))
  (kids : derives G (ArithmeticUniformSweepProvenance.call A p d old s r))
  (frame : ArithmeticUniformSweepBetaSource.frame G p old s d r L)
  (copy : derives G (ArithmeticUniformContractumSupply.certified (ArithmeticUniformSweepBetaSource.worker p s r d) C a h))
  (post : derives G (ArithmeticUniformSweepBeta.post p s r d a h))
  (lambda : derives G (ArithmeticFusedOccurrenceCopyHead.shape true (r 9)))
  (query : derives G (ArithmeticFusedOccurrenceCopyRequests.key
    (ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)
    true p (s 1) (ArithmeticUniformSweepBetaSource.app s) (ArithmeticUniformSweepBetaSource.label s) i j))
  (use : at_origin G (ArithmeticSelectedStampWitness.sub eta X) (subst_term eta Z)
    (ArithmeticOffsetSubstitutionSetup.subst_parameters eta P) (sub eta w) p (s 1)
    (s 2) (s 3) (s 10) (s 4) (s 5) i j result) : derives G result.
Proof.
  pose (perm := ArithmeticFusedOccurrenceCopyPolicy.permission _ _ _ _ _ _ _ _ _ site).
  pose (granted := ArithmeticDevelopedDeclarationGate.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ perm).
  pose (allow := and_right _ _ _ (ArithmeticDevelopedSourceDecode.depth_at_site
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ granted))).
  pose (s0 := ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ site).
  pose (k0 := ArithmeticFusedOccurrenceCopyPolicy.open_results _ _ _ _ _ _ _ _ _ _ _ _ _ kids).
  pose (fired := ArithmeticDevelopedRegisteredPrices.registered G Q p q d old s r L C a h s0 edges k0 frame copy post).
  pose (ready := ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled s0)).
  pose (supply := ArithmeticUniformSweepSite.supplied0 s0).
  eapply (at_issue G X Z P w base I U D V T oh th p q (s 0) (s 1) (s 2) (s 3)
    (s 10) (s 4) (s 5) (r 9) a (s 10) Zero i j result allow (and_left _ _ _ supply)).
  - apply and_intro; [ea_project ready|apply and_intro].
    + exact (ArithmeticDevelopedRegisteredBeta.raw_table G p q ready (and_left _ _ _ (and_right _ _ _ supply))).
    + ea_project ready.
  - exact ready.
  - exact fired.
  - exact (and_left _ _ _ (ArithmeticUniformSweepSite.parent s0)).
  - exact lambda.
  - exact query.
  - exact use.
Qed.
End ArithmeticDevelopedRegisteredRoute.
Print Assumptions ArithmeticDevelopedRegisteredRoute.from_parent.
Print Assumptions ArithmeticDevelopedRegisteredRoute.at_point.
Print Assumptions ArithmeticDevelopedRegisteredRoute.at_issue.
Print Assumptions ArithmeticDevelopedRegisteredRoute.at_launch.
