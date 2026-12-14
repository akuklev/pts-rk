(** Issue the ordinary regional predecessor key at a neutral endpoint of
    an original indexed cell's mixed history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
  EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions ArithmeticSuccessorDeductions ArithmeticPairDeductions
  ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRigid ArithmeticFusedOccurrenceCopyTree
  ArithmeticFusedOccurrenceCopySpineImage ArithmeticRankedOccurrenceInduction ArithmeticLiftedPassStorage
  ArithmeticDevelopedIndexedOrigin ArithmeticDevelopedLambdaFlow ArithmeticDevelopedPathInvariant
  ArithmeticDevelopedQueryPath ArithmeticFusedPathClosure ArithmeticFusedOccurrenceCopyQuerySpan
  ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests
  ArithmeticFusedSelectedQuery ArithmeticFusedSelectedOperandLookup ArithmeticDevelopedRegionalFiring ArithmeticDevelopedQueryInclusion
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport
  ArithmeticDevelopedFiringDecrease ArithmeticDevelopedSourcePolicy ArithmeticDevelopedRegisteredChildren
  ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedLookup ArithmeticFusedSelectedIndexedTable
  ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticDevelopedIssuedSource
  ArithmeticDevelopedPrefixedSpineFrame ArithmeticSelectedStampWitness ArithmeticTypedEnvironmentSyntax
  ArithmeticRankedLookupInterfaces ArithmeticHereditaryNormalSetup ArithmeticTypingFunctionality
  ArithmeticRankedRedexProgram ArithmeticFusedSelectedOperandQuery ArithmeticFusedSelectedSpineSyntax
  ArithmeticFusedSelectedApplication ArithmeticFusedSelectedIndexedPosition ArithmeticDevelopedOperandAncestry
  ArithmeticFusedSelectedPathRows ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedPathStart
  ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyBetaEdge
  ArithmeticFusedOccurrenceCopyChoice ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticUniformRankedNodes
  ArithmeticDevelopedPrefixSweep ArithmeticDevelopedOffsetSpine ArithmeticDevelopedOffsetChildren
  ArithmeticDevelopedOffsetPrefix ArithmeticCallCongruence ArithmeticOccurrenceRouteAlternatives ArithmeticDevelopedRigidReturn
  ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticLiftedPassInvariant
  ArithmeticDevelopedRegisteredTyping ArithmeticDevelopedSourceDecode ArithmeticDevelopedDeclarationGate
  ArithmeticFusedSelectedQueryPolicy ArithmeticFusedOccurrenceCopyPolicy ArithmeticOffsetSubstitutionSetup
  ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopySweep
  ArithmeticFusedSelectedOrigins ArithmeticUniformContractumSupply
  ArithmeticUniformStampObservers ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.

Module ArithmeticDevelopedRegionalChildQuery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction EAProofTactics.TransportLift.
Local Abbreviation head := (ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation vertex := ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation path := ArithmeticDevelopedQueryPath.path.
Local Abbreviation ready := ArithmeticLiftedPassStorage.ready.
Local Abbreviation rank := ArithmeticUniformStampObservers.rank_size.
Local Abbreviation fit := ArithmeticDevelopedPathInvariant.bounds.
Local Abbreviation rn := rename_term.
Local Abbreviation cell := ArithmeticFusedSelectedQuery.cell.
Local Abbreviation span := ArithmeticFusedOccurrenceCopyQuerySpan.span.
Local Abbreviation source := ArithmeticDevelopedIndexedOrigin.source.
Local Abbreviation family := ArithmeticDevelopedRegionalFiring.family.
Local Abbreviation seed := ArithmeticFusedSelectedOperandLookup.motive.
Local Abbreviation ordinary := (ArithmeticFusedOccurrenceCopyRequests.key (ArithmeticFusedOccurrenceCopyShiftQuery.motive seed) true).
Local Abbreviation key := (ArithmeticFusedOccurrenceCopyRequests.key (ArithmeticFusedOccurrenceCopyShiftQuery.motive family) true).

Local Definition lambda := ArithmeticRankedOccurrenceInduction.Motive
  (fun _ _ _ t _ _ _ => head t)
  (fun _ _ _ _ _ _ _ => ltac:(apply ArithmeticBoundedQuantifierBlocks.exists_bounded, bounded_eq))
  (fun _ _ _ _ _ _ _ _ _ => eq_refl)
  (fun _ _ _ t _ _ _ f => ArithmeticFusedOccurrenceCopyHead.shape_ren true t f)
  (fun _ _ _ t _ _ _ f => ArithmeticFusedOccurrenceCopyHead.shape_sub true t f).

Local Lemma advances G p q (grid : derives G (ready p q)) :
  ArithmeticDevelopedPathInvariant.advances G lambda p Zero Zero.
Proof.
  intros J f s bit more bounds edge prior. destruct bit.
  - eapply ArithmeticDevelopedIndexedOrigin.offset_lambda; [exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ edge)))|exact prior].
  - pose proof (more _ grid) as tables. rewrite ArithmeticLiftedPassStorage.ready_ren in tables.
    eapply ArithmeticDevelopedLambdaFlow.sweep; [exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ tables)))|
      exact (and_left _ _ _ edge)|exact prior].
Qed.

(** The path already bounds the encoded destination, which suffices to
    look it up in the separated set of lambda vertices. *)
Lemma lambda_along G p q n t l m u a (grid : derives G (ready p q)) (start : fit G p n t l)
  (walk : derives G (path p (vertex n t l) (vertex m u a))) (initial : derives G (head t)) :
  derives G (head u).
Proof.
  eapply (ArithmeticFusedOccurrenceCopySpineImage.fresh G lambda p Zero Zero).
  intros J f B more small table. rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
  pose proof (more _ walk) as route. rewrite ArithmeticDevelopedQueryPath.path_ren, !ArithmeticFusedOccurrenceCopyTree.key_ren in route.
  pose (p1 := ren f p). pose (dst := vertex (rn f m) (rn f u) (rn f a)).
  pose (closed := ArithmeticDevelopedPathInvariant.closed J lambda p1 Zero Zero B table
    (advances J p1 (ren f q) ltac:(lift more grid ArithmeticLiftedPassStorage.ready_ren))).
  pose proof (ArithmeticFiniteSetActions.use_member J (ArithmeticFusedOccurrenceCopySpineImage.pred lambda p1 Zero Zero)
    B (Succ (ArithmeticFusedOccurrenceCopyTree.size p1)) dst table
    (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (and_left _ _ _ (and_right _ _ _ route)))) as lookup.
  rewrite ArithmeticFusedOccurrenceCopySpineImage.pred_inst in lookup.
  eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3 (rank p1)); [|eapply forward; [exact lookup|]].
  - unfold ArithmeticQuantifierBlocks.raise. rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren.
    match goal with |- derives (?H :: ?K) _ =>
      pose proof (and_left _ _ _ (here K H)) as position; unfold ArithmeticClauseFormula.up, dst in position;
      rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in position;
      eapply ArithmeticFusedOccurrenceCopyRigid.change; [apply symmetry;
        exact (ArithmeticPairDeductions.first _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ position))|
        exact (and_right _ _ _ (here K H))]
    end.
  - eapply ArithmeticFusedPathClosure.use_link; [exact (and_right _ _ _ (and_right _ _ _ route))|exact small|
      rewrite ArithmeticDevelopedQueryPath.condition_at; exact closed|].
    destruct start as [[bn bt] bl].
    eapply (ArithmeticFusedOccurrenceCopySpineImage.insert J lambda p1 Zero Zero B _ _ _ table);
      [unfold p1; rewrite <- ArithmeticUniformStampObservers.rank_ren; exact (more _ bn)|
       unfold p1; rewrite <- ArithmeticUniformStampObservers.rank_ren; exact (more _ bt)|
       unfold p1; rewrite <- ArithmeticUniformStampObservers.rank_ren; exact (more _ bl)|
       lift more initial ArithmeticFusedOccurrenceCopyHead.shape_ren].
Qed.

Local Lemma carry G Q p n t l m u a i j (seed : derives G (span Q p n t l i j))
  (walk : derives G (path p (vertex n t l) (vertex m u a))) : derives G (span Q p m u a i j).
Proof.
  apply ArithmeticFusedOccurrenceCopyQuerySpan.introduce. intros J f B more small laws.
  pose proof (more _ walk) as route. rewrite ArithmeticDevelopedQueryPath.path_ren, !ArithmeticFusedOccurrenceCopyTree.key_ren in route.
  eapply ArithmeticFusedPathClosure.use_link; [exact (and_right _ _ _ (and_right _ _ _ route))|exact small| |].
  - rewrite ArithmeticDevelopedQueryPath.condition_at. apply ArithmeticBoundedQuantifierBlocks.introduce.
    exact (and_right _ _ _ (ArithmeticBoundedQuantifierBlocks.fresh 7 _ J _ laws)).
  - eapply ArithmeticFusedOccurrenceCopyQuerySpan.specialize; [exact small|lift more seed ArithmeticFusedOccurrenceCopyQuerySpan.span_ren|exact laws].
Qed.

Theorem from_cell G p q n t l m u a i j (grid : derives G (ready p q)) (start : fit G p n t l)
  (original : derives G (cell p Zero n t l i j))
  (walk : derives G (path p (vertex n t l) (vertex m u a))) (neutral : derives G (Not (head u))) :
  derives G (ordinary p m u a i j).
Proof.
  assert (flat : derives G (Not (head t))).
  { apply imp_intro. eapply imp_elim; [apply under; exact neutral|].
    eapply (lambda_along _ p q n t l m u a); [apply under; exact grid|
      destruct start as [[bn bt] bl]; repeat split; apply under; assumption|apply under; exact walk|apply here]. }
  apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral; [|exact neutral].
  apply ArithmeticFusedOccurrenceCopyShiftQuery.enter. eapply carry; [|exact walk].
  destruct start as [[bn bt] bl]. apply (ArithmeticFusedOccurrenceCopyQuerySpan.seed _ _ _ _ _ _ _ _ bn bt bl).
  apply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral; [|exact flat].
  exact (ArithmeticFusedSelectedOperandLookup.original _ true _ _ _ _ _ _ original).
Qed.

Theorem ordinary_from_source G p q m u a i j (grid : derives G (ready p q))
  (indexed : derives G (source p i j (vertex m u a))) (neutral : derives G (Not (head u))) :
  derives G (ordinary p m u a i j).
Proof.
  eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3 (rank p)); [|exact indexed].
  unfold ArithmeticQuantifierBlocks.raise. pose (f := fun k => 3+k).
  match goal with |- derives (?H :: ?K) _ =>
    pose (more := ArithmeticSourceModelWitnesses.under_block 3 G (rank p) H);
    pose (witness := here K H)
  end.
  unfold ordinary, ArithmeticFusedOccurrenceCopyRequests.key. rewrite ArithmeticRankedOccurrenceInduction.test_rename.
  pose proof (and_right _ _ _ witness) as walk. unfold ArithmeticClauseFormula.up in walk.
  rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in walk.
  eapply (from_cell _ (ren f p) (ren f q) (Var 2) (Var 1) (Var 0) (rn f m) (rn f u) (rn f a) (rn f i) (rn f j)).
  - lift more grid ArithmeticLiftedPassStorage.ready_ren.
  - repeat split; rewrite <- ArithmeticUniformStampObservers.rank_ren; apply under, ArithmeticClauseAssignments.variable_bound; lia.
  - exact (and_left _ _ _ witness).
  - exact walk.
  - pose proof (more _ neutral) as neg. unfold Not in neg. cbn [rename_formula] in neg.
    rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in neg. exact neg.
Qed.
Theorem from_source G p q m u a i j (grid : derives G (ready p q))
  (indexed : derives G (source p i j (vertex m u a))) (neutral : derives G (Not (head u))) :
  derives G (key p m u a i j).
Proof.
  apply (ArithmeticDevelopedQueryInclusion.lift seed family ArithmeticDevelopedRegionalFiring.included).
  exact (ordinary_from_source _ _ _ _ _ _ _ _ grid indexed neutral).
Qed.

Local Abbreviation reg := ArithmeticDevelopedRegisteredChildren.entry.
Local Abbreviation paid := ArithmeticDevelopedSourcePolicy.facts.
Local Abbreviation pi := (ArithmeticCheckerProgram.binary TPi).
Local Abbreviation app := (ArithmeticCheckerProgram.binary TApp).
Local Abbreviation tag := ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation obs := ArithmeticSelectedStampWitness.obs.
Local Abbreviation grades := ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation cap := ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation pick := ArithmeticFusedOccurrenceCopyChoice.picked.
Local Ltac fields := repeat first [split|exact tt|apply eq_reflexivity|assumption|apply symmetry; assumption].

(** Invert the one registered parent. Its right child's registered type and
    the original operand formation agree by uniqueness of original typing. *)
Theorem right_cell G X Z P w I U D V T oh th a fn x C l f y fee fl b g h A B ca i cb j p
  (grant : derives G (paid X Z P w I U D V T oh th))
  (address : derives G (Eq (p 29) I)) (width : derives G (Eq (p 30) (cap X w)))
  (parent : derives G (reg X Z P w a (app fn x) l (app f y) (tag fee fl b) C g h))
  (operand : derives G (ty (obs X) (a 0) (a 1) x (pi A B)))
  (formed : derives G (grades (obs X) (a 0) (a 1) A B ca i cb j)) :
  derives G (cell p Zero (a 4) y b i j).
Proof.
  assert (book : derives G (ArithmeticFusedSelectedIndexedTable.book X Z P w I)) by ea_project grant.
  assert (cfg : derives G (ArithmeticHereditaryNormalSetup.conditions (obs X))) by ea_project grant.
  eapply (ArithmeticDevelopedRegisteredChildren.at_source G X Z P w I U D V T oh th
    a fn x C l (app f y) (tag fee fl b) g h _ grant parent).
  intros J z o uf ux bl br more raw mark signed children.
  unfold cell. rewrite ArithmeticCheckerFacts.fact_rename.
  rewrite ArithmeticBinaryConstructors.binary_rename in raw. rewrite ArithmeticDevelopedPrefixedSpineFrame.tag_ren in mark.
  pose (term_eq := ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
  pose (mark_eq := ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ mark)).
  pose (child := and_right _ _ _ children).
  pose (rows := and_right _ _ _ child). pose (typing := and_left _ _ _ (and_right _ _ _ rows)).
  pose proof (more _ operand) as typed. rewrite ArithmeticTypedEnvironmentSyntax.typing_rename, ArithmeticBinaryConstructors.binary_rename in typed.
  pose (Y := ArithmeticSelectedStampWitness.ren z X). pose (w1 := ren z w).
  assert (models : derives J (ArithmeticHereditaryNormalSetup.conditions (obs Y)))
    by (lift more cfg ArithmeticHereditaryNormalSetup.conditions_rename).
  pose (same := ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _
    (ArithmeticHereditaryNormalSetup.original_model _ _ models) (ArithmeticHereditaryNormalSetup.normal_model _ _ models) typing typed).
  pose (p1 := ren z p). pose (booked := ArithmeticFusedSelectedQuery.store p1 (rn z I) (cap Y w1)).
  pose (saved := ArithmeticFusedSelectedIndexedLookup.at_node J Y (rn z Z) _ w1 booked
    (rn z (a 0)) (rn z (a 1)) (rn z (a 2)) (rn z (a 3)) (rn z (a 4)) (rn z (a 5))
    (rn z x) (o 12) ux br (rn z A) (rn z B) (rn z ca) (rn z i) (rn z cb) (rn z j)
    ltac:(lift more book ArithmeticFusedSelectedIndexedTable.book_ren) eq_refl (and_left _ _ _ child)
    ltac:(eapply ArithmeticFactTransport.transport; [|exact (and_left _ _ _ rows)]; fields) typed
    ltac:(lift more formed ArithmeticRankedLookupInterfaces.grades_ren)
    (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rows))) (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rows)))).
  pose proof (more _ width) as width1. cbn [rename_formula] in width1. rewrite ArithmeticFusedSelectedQueryTable.cap_ren in width1.
  pose (located := ArithmeticDevelopedIssuedSource.transferred J booked (p1 29) (p1 30) Zero
    (rn z (a 4)) ux br (rn z i) (rn z j) (symmetry _ _ _ (more _ address)) (symmetry _ _ _ width1) saved).
  eapply ArithmeticFactTransport.transport; [|exact located]; fields.
Qed.

Local Abbreviation data := ArithmeticFusedSelectedSpineSyntax.data.
Local Abbreviation label := ArithmeticFusedSelectedApplication.label.
Local Abbreviation values := ArithmeticFusedSelectedQuerySource.values.
Local Abbreviation labels := ArithmeticFusedSelectedQuerySource.labels.
Local Abbreviation packet := ArithmeticFusedSelectedOperandQuery.source.
Local Definition root (w : nat -> term) k := nth k [w 0; w 1; Zero; w 4; w 3; w 5] Zero.

(** A booked original application exposes its operand's own product and
    both formation grades. Reconstruct the root registration from the
    signed grant and the marked substitution recorded in that packet. *)
Theorem signed_cell G X Z P w I U D V T oh th p z
  (observer : derives G (ArithmeticSelectedStampLeaves.ready X))
  (grant : derives G (paid X Z P w I U D V T oh th))
  (address : derives G (Eq (p 29) I)) (width : derives G (Eq (p 30) (cap X w)))
  (caller : derives G (packet X w z))
  (subject : derives G (Eq (w 12) (app (z 0) (z 1))))
  (stamp : derives G (Eq (w 13) (label (data z)))) :
  derives G (cell p Zero (w 3) (z 18) (z 20) (z 25) (z 27)).
Proof.
  pose (application := and_left _ _ _ caller).
  pose (signed := and_left _ _ _ (and_right _ _ _ application)).
  pose (original := and_left _ _ _ signed).
  pose (typed := and_left _ _ _ (and_right _ _ _ original)).
  pose (chosen := and_left _ _ _ (and_right _ _ _ (and_right _ _ _ application))).
  pose (copy := and_right _ _ _ (and_right _ _ _ (and_right _ _ _ application))).
  pose (position := ArithmeticFusedSelectedIndexedPosition.start G X P w _ _ _ _ _ observer
    ltac:(ea_project grant) typed chosen copy).
  pose (support := ArithmeticDevelopedOperandAncestry.from_grant G X Z P w I U D V T oh th Zero grant).
  pose (start := ArithmeticFusedSelectedPathRows.root G (w 14) (ArithmeticFusedSelectedQuerySource.width X w)
    (w 1) (w 12) (w 13) (and_left _ _ _ support) (and_right _ _ _ support)).
  assert (stored : derives G (ArithmeticFusedSelectedTypedMarkWitness.signed X Z (w 0) (w 1) (w 12)
    T Zero (w 13) th)) by ea_project grant.
  pose (root_type := and_right _ _ _ (ArithmeticDevelopedRegisteredTyping.from_grant _ _ _ _ _ _ _ _ _ _ _ _ grant)).
  eapply (right_cell G X Z P w I U D V T oh th (root w) (z 0) (z 1) T
    (label (data z)) (z 17) (z 18) (z 21) (z 19) (z 20) Zero th (z 22) (z 23)
    (z 24) (z 25) (z 26) (z 27) p grant address width).
  - apply and_intro; [apply and_intro; [|exact position]|].
    + eapply ArithmeticFactTransport.transport; [|exact start]; fields.
    + apply and_intro; [eapply ArithmeticFactTransport.transport; [|exact (and_right _ _ _ stored)]; fields|].
      apply and_intro; [eapply ArithmeticFactTransport.transport; [|exact root_type]; fields|apply and_intro; [exact (and_left _ _ _ original)|]].
      eapply ArithmeticFactTransport.transport; [|exact (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ stored))))]; fields.
  - pose (domain := and_left _ _ _ (and_right _ _ _ caller)).
    eapply ArithmeticFactTransport.transport; [|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ original))))]; fields.
  - exact (and_right _ _ _ (and_right _ _ _ caller)).
Qed.

Local Abbreviation fixed := ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Local Abbreviation origins := (ArithmeticFusedOccurrenceCopyBetaEdge.origins (fixed family)).
Local Abbreviation tables := ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation permit := ArithmeticDevelopedDeclarationGate.permit.
Local Abbreviation observed := ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation entry := ArithmeticRankedRedexCases.entry.
Local Abbreviation pars := ArithmeticUniformRankedNodes.pars.

Local Abbreviation prefix := ArithmeticDevelopedOffsetPrefix.path.

Local Lemma change_end G p x y z (same : derives G (Eq y z)) (walk : derives G (path p x y)) :
  derives G (path p x z).
Proof.
  pose (cast := eq_subst G y z (path (ren S p) (shift_term x) (Var 0)) same).
  unfold inst in cast. rewrite !ArithmeticDevelopedQueryPath.path_sub, !instantiate_shift_term in cast.
  match type of cast with derives _ (path ?p0 _ _) -> derives _ (path ?p1 _ _) =>
    rewrite (ArithmeticDevelopedQueryPath.path_ext p0 p _ _ (fun k => instantiate_shift_term _ _)),
            (ArithmeticDevelopedQueryPath.path_ext p1 p _ _ (fun k => instantiate_shift_term _ _)) in cast
  end. exact (cast walk).
Qed.

(** Project the entire copied application's offset prefix to the exact
    marked argument of the final physical application. *)
Lemma right_history G p n f x k l b m F y j L a
  (bank : derives G (ArithmeticUniformStampObservers.models p))
  (start : fit G p n (app f x) (tag k l b)) (stop : fit G p m (app F y) (tag j L a))
  (parent : derives G (prefix p (vertex n (app f x) (tag k l b)) (vertex m (app F y) (tag j L a)))) :
  derives G (path p (vertex n x b) (vertex m y a)).
Proof.
  pose (kids := ArithmeticDevelopedOffsetSpine.project _ _ _ _ _ _ _ _ _ _ _ bank start stop parent).
  eapply (ArithmeticDevelopedOffsetChildren.open_children _ _ _ _ _ _ _ _ kids).
  intros J h s more parts. rewrite ArithmeticDevelopedQueryPath.path_ren, !ArithmeticFusedOccurrenceCopyTree.key_ren.
  pose proof (and_left _ _ _ parts) as raw. rewrite ArithmeticBinaryConstructors.binary_rename in raw.
  pose proof (and_left _ _ _ (and_right _ _ _ parts)) as mark. rewrite ArithmeticDevelopedPrefixedSpineFrame.tag_ren in mark.
  pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts))) as walk.
  rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in walk.
  eapply change_end; [|exact (ArithmeticDevelopedOffsetPrefix.forget _ _ _ _ walk)].
  unfold vertex. apply ArithmeticCallCongruence.pair_equal; [apply eq_reflexivity|].
  apply ArithmeticCallCongruence.pair_equal; apply symmetry.
  - exact (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ raw).
  - exact (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ mark)).
Qed.

(** At a selected body the lambda-body alternative of [origins] is
    impossible. Its argument alternative asks at the input term and stamp. *)
Lemma selected_origins G p box s r i j (chosen : derives G (pick box Zero (r 3)))
  (right : derives G (key p (s 1) (s 3) (s 5) i j)) : derives G (origins p box s r i j).
Proof.
  apply and_intro; [apply imp_intro, false_elim|apply imp_intro, imp_intro, under, under; exact right].
  eapply (ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language
    _ true box Zero (r 3) Zero Zero Zero); [apply under; exact chosen|].
  intros J f v more fit0 picked.
  pose (flat := ArithmeticDevelopedRigidReturn.not_lambda J TVar (v 0) (rn f (r 3))
    ltac:(discriminate) (and_left _ _ _ picked)).
  eapply imp_elim; [exact flat|lift more (here G (head (r 3))) ArithmeticFusedOccurrenceCopyHead.shape_ren].
Qed.

(** The selected branch of the actual regional booking at the two
    formation grades of the signed caller's proper right operand. *)
Theorem selected_at_firing G X Z P w base I U D V T oh th p q d old s r L C a h z bc bg bh
  (eta := ArithmeticFusedSelectedQueryPolicy.env p)
  (Y := ArithmeticSelectedStampWitness.sub eta X) (w1 := sub eta w)
  (site : ArithmeticUniformSweepSite.site G
    (observed (fixed family) (permit X Z P w base I U D V T oh th)) p q d
    (ArithmeticRankedRedexProgram.Application old) s (r 9))
  (frame : ArithmeticUniformSweepBetaSource.frame G p old s d r L)
  (certificate : derives G (ArithmeticUniformContractumSupply.certified
    (ArithmeticUniformSweepBetaSource.worker p s r d) C a h))
  (observer : derives G (ArithmeticSelectedStampLeaves.ready Y))
  (caller : derives G (packet Y w1 z))
  (subject : derives G (Eq (w1 12) (app (z 0) (z 1))))
  (stamp : derives G (Eq (w1 13) (label (data z))))
  (copied : derives G (entry (pars p) bc (w1 3) (values z) (labels z) bg bh))
  (history : (derives G (path p (vertex (w1 3) (z 18) (z 20)) (vertex (s 1) (s 3) (s 5))) +
    derives G (prefix p (vertex (w1 3) (values z) (labels z))
      (vertex (s 1) (app (s 2) (s 3)) (tag (s 10) (s 4) (s 5)))))%type)
  (neutral : derives G (Not (head (s 3))))
  (chosen : derives G (pick (tables p s r d C) Zero (r 3))) :
  derives G (And (key p (s 1) (s 3) (s 5) (z 25) (z 27))
    (And (origins p (tables p s r d C) s r (z 25) (z 27))
      (And (Eq (r 9) (r 6)) (Eq a (r 7))))).
Proof.
  pose (allowed := ArithmeticFusedOccurrenceCopyPolicy.permission _ _ _ _ _ _ _ _ _ site).
  pose (purchase := ArithmeticDevelopedDeclarationGate.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ allowed).
  pose (source_policy := and_right _ _ _ (ArithmeticDevelopedSourceDecode.depth_at_site G X Z P w base I U D V T oh th p q
    (and_left _ _ _ purchase))).
  pose (funding := ArithmeticDevelopedSourceDecode.at_site G X Z P w base I U D V T oh th p q source_policy).
  pose (indexed := signed_cell G Y (subst_term eta Z) (ArithmeticOffsetSubstitutionSetup.subst_parameters eta P) w1
    (subst_term eta I) (subst_term eta U) (subst_term eta D) (subst_term eta V) (subst_term eta T)
    (subst_term eta oh) (subst_term eta th) p z observer
    (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ funding))) (and_left _ _ _ funding)
    (and_left _ _ _ (and_right _ _ _ funding)) caller subject stamp).
  pose (direct := ArithmeticFusedOccurrenceCopyPolicy.open_site _ _ _ _ _ _ _ _ _ site).
  pose (grid := ArithmeticLiftedPassInvariant.graphs _
    (ArithmeticFusedOccurrenceCopySweep.enrich (ArithmeticFusedOccurrenceCopyMotive.linked
       (ArithmeticFusedOccurrenceCopyDeep.nested ArithmeticFusedSelectedOrigins.motive (fixed family)) (fixed family)))
    _ _ (ArithmeticUniformSweepSite.enabled direct)).
  pose (field := ArithmeticRankedCompactRows.field G (pars p) bc (w1 3) (values z) (labels z) bg bh).
  pose (bounds := ArithmeticDevelopedPrefixSweep.right_bounds G p (w1 3) (z 17) (z 18) (z 21) (z 19) (z 20)
    (field 1 copied, field 2 copied, field 3 copied)).
  assert (walk : derives G (path p (vertex (w1 3) (z 18) (z 20)) (vertex (s 1) (s 3) (s 5)))).
  { destruct history as [mixed|parent]; [exact mixed|].
    pose (last := and_left _ _ _ (ArithmeticUniformSweepSite.parent site)).
    pose (end_field := ArithmeticRankedCompactRows.field G (pars p) (s 0) (s 1) (app (s 2) (s 3))
      (tag (s 10) (s 4) (s 5)) (s 10) Zero).
    exact (right_history G p (w1 3) (z 17) (z 18) (z 21) (z 19) (z 20)
      (s 1) (s 2) (s 3) (s 10) (s 4) (s 5) (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ frame)
      (field 1 copied, field 2 copied, field 3 copied)
      (end_field 1 last, end_field 2 last, end_field 3 last) parent). }
  destruct bounds as [[bn bt] bl].
  pose (origin := ArithmeticDevelopedIndexedOrigin.pack G p (z 25) (z 27) (vertex (s 1) (s 3) (s 5))
    (w1 3) (z 18) (z 20) bn bt bl (and_intro _ _ _ indexed walk)).
  pose (issued := from_source _ _ _ _ _ _ _ _ grid origin neutral).
  pose (copy := ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d old s r L C a h frame certificate).
  apply and_intro; [exact issued|apply and_intro; [exact (selected_origins _ _ _ _ _ _ _ chosen issued)|]].
  exact (ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _
    (and_left _ _ _ copy) (and_right _ _ _ copy) chosen).
Qed.

End ArithmeticDevelopedRegionalChildQuery.
Print Assumptions ArithmeticDevelopedRegionalChildQuery.lambda_along.
Print Assumptions ArithmeticDevelopedRegionalChildQuery.from_cell.
Print Assumptions ArithmeticDevelopedRegionalChildQuery.ordinary_from_source.
Print Assumptions ArithmeticDevelopedRegionalChildQuery.from_source.
Print Assumptions ArithmeticDevelopedRegionalChildQuery.right_cell.
Print Assumptions ArithmeticDevelopedRegionalChildQuery.signed_cell.
Print Assumptions ArithmeticDevelopedRegionalChildQuery.right_history.
Print Assumptions ArithmeticDevelopedRegionalChildQuery.selected_origins.
Print Assumptions ArithmeticDevelopedRegionalChildQuery.selected_at_firing.
