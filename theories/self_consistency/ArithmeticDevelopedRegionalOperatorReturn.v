(** Recover the demanded grades of a retained application's operator from
    the signed application and an earlier return for that operator. The
    earlier checker may assign a different product code and rank bound. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticPairDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingFunctionality ArithmeticRankedLookupInterfaces
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedLambdaComparison ArithmeticOriginalApplicationOccurrences
 ArithmeticRankStampWitness ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticDevelopedClassifierOperatorCap ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRoot
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyRigid
 ArithmeticDevelopedOffsetSpine ArithmeticDevelopedOffsetChildren ArithmeticDevelopedOffsetContractum ArithmeticDevelopedPrefixSweep
 ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticCallSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedObservedNode ArithmeticDevelopedNormalHistory ArithmeticDevelopedQueryPath ArithmeticLiftedPassStorage
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticDevelopedRegionalFiring ArithmeticDevelopedTypedInert
 ArithmeticDevelopedInertPath ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedZeroHead ArithmeticJointBetaInputs
 ArithmeticDevelopedPathInvariant ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticDevelopedRegisteredChildren
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks ArithmeticDevelopedFiringDecrease ArithmeticCallBounds EAProofTactics
 ArithmeticDevelopedOffsetGrade ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree
 ArithmeticDevelopedReturnedBinderOrigin ArithmeticDevelopedTerminalOffset ArithmeticFusedOccurrenceCopyActiveLayer
 ArithmeticRankedSubstitutionNodeData ArithmeticRankedOccurrenceInduction ArithmeticFusedPathDeclarationNestedLambda.
Module ArithmeticDevelopedRegionalOperatorReturn.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation form:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation pi:=(binary TPi). Local Abbreviation read:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation asked:=(ArithmeticFusedOccurrenceCopyRoot.requested true).
Local Abbreviation row:=ArithmeticRankedRedexCases.entry. Local Abbreviation bank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation head:=(ArithmeticFusedOccurrenceCopyHead.shape true). Local Abbreviation src:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation grid:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation tag:=ArithmeticRankedRedexProgram.app_stamp.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption|apply symmetry;assumption].

(** Both formation pairs are computed in their own original context. The
    registered endpoint only identifies a marked term and a rank row. *)
Theorem from_classifier G M N D t U V ca a cb b n E f A B da i db j
 W m v mark P d depth u l g flag
 (valid:derives G(conditions M))(typed:derives G(ty M N D t(pi U V)))
 (grades:derives G(form M N D U V ca a cb b))(current:derives G(ty M n E f(pi A B)))
 (expected:derives G(form M n E A B da i db j))
 (lev:derives G(Eq N n))(ctx:derives G(Eq D E))(name:derives G(Eq t f))
 (earlier:derives G(bank W))(model:derives G(bank P))(observed:derives G(asked W m v mark a b))
 (subj:derives G(Eq u v))(stamp:derives G(Eq l mark))(out:derives G(row P d depth u l g flag))(lam:derives G(head u)):
 derives G(read P depth u l i j).
Proof.
 assert(old:derives G(ty M n E f(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact typed];eqs).
 pose(same:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _
   (original_model _ _ valid)(normal_model _ _ valid)old current).
 assert(parts:derives G(form M n E U V ca a cb b)).
 { apply and_intro.
   - eapply ArithmeticFusedPathDeclarationNestedLambda.sorted_at;[exact lev|exact ctx|eapply and_left;exact grades].
   - eapply ArithmeticFusedPathDeclarationNestedLambda.sorted_at;[apply successor;exact lev|
      apply ArithmeticBinaryConstructors.binary_equal;[exact ctx|apply eq_reflexivity]|eapply and_right;exact grades]. }
 pose(pair:=ArithmeticRankedLookupInterfaces.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid parts expected same).
 pose(known:=imp_elim _ _ _ observed(ArithmeticFusedOccurrenceCopyRigid.change _ true _ _ subj lam)).
 pose(placed:=ArithmeticFusedOccurrenceCopyInterfaceUse.point _ _ _ _ _ u l _ _ subj stamp known).
 eapply ArithmeticDevelopedReturnedBinderOrigin.regrade;[eapply ArithmeticDevelopedTerminalOffset.register;
    [exact earlier|exact model|exact placed|exact out]|eapply and_left;exact pair|eapply and_right;exact pair].
Qed.

Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation path:=ArithmeticDevelopedOffsetPrefix.path.
Local Abbreviation vertex:=ArithmeticFusedOccurrenceCopyTree.key.
Local Abbreviation fits:=ArithmeticDevelopedOffsetInduction.bounds.

Local Lemma signed_argument G X n E f x T o (signed:derives G(origin X n E f x T o)):
 derives G(row(grid X)Zero n x(o 12)(o 3)(o 13)).
Proof.
 pose(labels:=and_right _ _ _ (and_right _ _ _ signed)).
 pose(child:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ labels))).
 exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ child))).
Qed.

Lemma at_prices G X n E f x T o p xg j N D t U V ca a cb0 b W m u0 l0 d depth u l g flag
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(signed:derives G(origin X n E f x T o))
 (model:derives G(ArithmeticUniformStampObservers.models p))
 (ag:derives G(Eq xg(o 3)))(pair:derives G(Eq j(o 5)))
 (typed:derives G(ty(src X)N D t(pi U V)))(grades:derives G(form(src X)N D U V ca a cb0 b))
 (lev:derives G(Eq N n))(ctx:derives G(Eq D E))(operator:derives G(Eq t f))
 (earlier:derives G(bank W))(check:derives G(asked W m u0 l0 a b))
 (subj:derives G(Eq u u0))(stamp:derives G(Eq l l0))(out:derives G(row(pars p)d depth u l g flag))
 (lam:derives G(head u)):derives G(read(pars p)depth u l xg j).
Proof.
 pose(top:=and_left _ _ _ signed).
 pose(model0:=and_left _ _ _ (and_right _ _ _ model)).
 eapply ArithmeticDevelopedReturnedBinderOrigin.regrade;[|apply symmetry;exact ag|apply symmetry;exact pair].
 eapply(from_classifier G(src X)N D t U V ca a cb0 b n E f(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)
   W m u0 l0(pars p)d depth u l g flag).
 - eapply and_left;exact ready.
 - exact typed.
 - exact grades.
 - eapply and_left;do 2 eapply and_right;exact top.
 - do 4 eapply and_right;exact top.
 - exact lev.
 - exact ctx.
 - exact operator.
 - exact earlier.
 - exact model0.
 - exact check.
 - exact subj.
 - exact stamp.
 - exact out.
 - exact lam.
Qed.

Import EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Theorem at_observation G X n E f x T o p xg j N D t U V ca a cb0 b W m u0 l0 depth u l
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(signed:derives G(origin X n E f x T o))
 (model:derives G(ArithmeticUniformStampObservers.models p))
 (ag:derives G(Eq xg(o 3)))(pair:derives G(Eq j(o 5)))
 (typed:derives G(ty(src X)N D t(pi U V)))(grades:derives G(form(src X)N D U V ca a cb0 b))
 (lev:derives G(Eq N n))(ctx:derives G(Eq D E))(operator:derives G(Eq t f))
 (earlier:derives G(bank W))(check:derives G(asked W m u0 l0 a b))
 (subj:derives G(Eq u u0))(stamp:derives G(Eq l l0))(out:derives G(ArithmeticDevelopedObservedNode.now p depth u l))
 (lam:derives G(head u)):derives G(read(pars p)depth u l xg j).
Proof.
 eapply(ArithmeticDevelopedObservedNode.open_node G p depth u l _ out);intros J z d g h more registered.
 rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 eapply(at_prices J(rx z X)(rn z n)(rn z E)(rn z f)(rn z x)(rn z T)(rr z o)(rr z p)(rn z xg)(rn z j)
    (rn z N)(rn z D)(rn z t)(rn z U)(rn z V)(rn z ca)(rn z a)(rn z cb0)(rn z b)
    (rr z W)(rn z m)(rn z u0)(rn z l0)d(rn z depth)(rn z u)(rn z l)g h).
 - lift more ready ArithmeticSelectedStampLeaves.ready_ren.
 - lift more signed ArithmeticOriginalApplicationOccurrences.origin_ren.
 - lift more model ArithmeticUniformStampObservers.models_ren.
 - exact(more _ ag).
 - exact(more _ pair).
 - pose proof(more _ typed)as source0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in source0;exact source0.
 - lift more grades ArithmeticRankedLookupInterfaces.grades_ren.
 - exact(more _ lev).
 - exact(more _ ctx).
 - exact(more _ operator).
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more earlier).
 - pose proof(more _ check)as bill;unfold asked in bill;cbn[rename_formula]in bill.
   rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticFusedOccurrenceCopyInterface.reading_ren in bill;exact bill.
 - exact(more _ subj).
 - exact(more _ stamp).
 - exact registered.
 - lift more lam ArithmeticFusedOccurrenceCopyHead.shape_ren.
Qed.

Theorem at_retained G X n E f x T o p Q cb P s r v z physical arg j i fl xl cap fg fh xg xh k y lab price
 N D t U V ca a cb0 b W m u0 l0 d depth u l g flag
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))
 (origin:derives G(ArithmeticOriginalApplicationOccurrences.origin X n E f x T o))
 (site:ArithmeticFusedOccurrenceCopyActiveLayer.location G Q p cb P s r false v z physical arg j i fl xl cap fg fh xg xh k y lab price)
 (model:derives G(ArithmeticUniformStampObservers.models p))
 (old_arg:derives G(Eq arg x))
 (old_mark:derives G(Eq(tag j fl xl)(tag(o 5)(o 10)(o 12))))
 (typed:derives G(ty(src X)N D t(pi U V)))(grades:derives G(form(src X)N D U V ca a cb0 b))
 (lev:derives G(Eq N n))(ctx:derives G(Eq D E))(operator:derives G(Eq t f))
 (earlier:derives G(bank W))(check:derives G(asked W m u0 l0 a b))
 (subj:derives G(Eq u u0))(stamp:derives G(Eq l l0))(out:derives G(row(pars p)d depth u l g flag))
 (lam:derives G(head u)):derives G(read(pars p)depth u l xg j).
Proof.
 destruct site as [physical_row kids prior left right off lexical copy].
 pose(raw:=signed_argument _ _ _ _ _ _ _ _ origin).
 pose(model0:=and_left _ _ _ (and_right _ _ _ model)).
 pose(source0:=and_left _ _ _ (and_right _ _ _ ready)).
 pose(ag:=ArithmeticDevelopedClassifierOperatorCap.match_grade G(pars p)(grid X)cap(Succ(z 1))Zero n
    arg xl x(o 12)xg xh(o 3)(o 13)model0 source0(and_left _ _ _ right)raw old_arg
    (ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ old_mark))).
 pose(pair:=ArithmeticPairDeductions.first _ _ _ _ _ old_mark).
 exact(at_prices G X n E f x T o p xg j N D t U V ca a cb0 b W m u0 l0 d depth u l g flag
    ready origin model ag pair typed grades lev ctx operator earlier check subj stamp out lam).
Qed.

(** Registration of the original marked argument at the start of the offset
    history only needs the source checker's row. The physical observer
    supplies the other end of the path at the actual right child. *)
Theorem along_argument G X n E f x T o p Q cb P s r v z physical arg j i fl xl cap fg fh xg xh k y lab price
 N D t U V ca a cb0 b W m u0 l0 d depth u l g flag
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))
 (origin:derives G(ArithmeticOriginalApplicationOccurrences.origin X n E f x T o))
 (site:ArithmeticFusedOccurrenceCopyActiveLayer.location G Q p cb P s r false v z physical arg j i fl xl cap fg fh xg xh k y lab price)
 (model:derives G(ArithmeticUniformStampObservers.models p))
 (fit:fits G p n x(o 12))
 (route:derives G(path p(vertex n x(o 12))(vertex(Succ(z 1))arg xl)))
 (old_mark:derives G(Eq(tag j fl xl)(tag(o 5)(o 10)(o 12))))
 (typed:derives G(ty(src X)N D t(pi U V)))(grades:derives G(form(src X)N D U V ca a cb0 b))
 (lev:derives G(Eq N n))(ctx:derives G(Eq D E))(operator:derives G(Eq t f))
 (earlier:derives G(bank W))(check:derives G(asked W m u0 l0 a b))
 (subj:derives G(Eq u u0))(stamp:derives G(Eq l l0))(out:derives G(row(pars p)d depth u l g flag))
 (lam:derives G(head u)):derives G(read(pars p)depth u l xg j).
Proof.
 destruct site as [physical_row kids prior left right off lexical copy].
 pose(raw:=signed_argument _ _ _ _ _ _ _ _ origin).
 pose(source0:=and_left _ _ _ (and_right _ _ _ ready)).
 pose(ag:=ArithmeticDevelopedOffsetGrade.from_signed G(grid X)p n x(o 12)(o 3)(o 13)(Succ(z 1))arg xl cap xg xh
   model source0 raw(and_left _ _ _ right)fit route).
 pose(fee:=ArithmeticPairDeductions.first _ _ _ _ _ old_mark).
 exact(at_prices G X n E f x T o p xg j N D t U V ca a cb0 b W m u0 l0 d depth u l g flag
    ready origin model(symmetry _ _ _ ag)fee typed grades lev ctx operator earlier check subj stamp out lam).
Qed.
(** A single history of the whole original application determines both
    prices at the copied site, including the right child's shifted grade. *)
Theorem signed_prices G X n E f x T o p Q cb P s r v z physical arg j i fl xl cap fg fh xg xh k y lab price
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(signed:derives G(origin X n E f x T o))
 (site:ArithmeticFusedOccurrenceCopyActiveLayer.location G Q p cb P s r false v z physical arg j i fl xl cap fg fh xg xh k y lab price)
 (md:derives G(ArithmeticUniformStampObservers.models p))
 (first:fits G p n(binary TApp f x)(tag(o 5)(o 10)(o 12)))
 (last:fits G p (Succ(z 1))(binary TApp physical arg)(tag j fl xl))
 (route:derives G(path p(vertex n(binary TApp f x)(tag(o 5)(o 10)(o 12)))
                         (vertex(Succ(z 1))(binary TApp physical arg)(tag j fl xl)))):
 derives G(And(Eq xg(o 3))(Eq j(o 5))).
Proof.
 pose(labels:=ArithmeticDevelopedOffsetInduction.same_label _ _ _ _ _ _ _ _ first last route).
 apply and_intro;[|exact(ArithmeticPairDeductions.first _ _ _ _ _ labels)].
 pose(kids:=ArithmeticDevelopedOffsetSpine.project _ _ _ _ _ _ _ _ _ _ _ md first last route).
 pose proof(signed_argument _ _ _ _ _ _ _ _ signed)as src0;unfold row in src0.
 pose(fit:=ArithmeticDevelopedPrefixSweep.right_bounds _ _ _ _ _ _ _ _ first).
 destruct site as [_ _ _ _ right _ _ _].
 assert(dst0:derives G(ArithmeticDevelopedObservedNode.atom0 p(Succ(z 1))arg xl cap xg xh))by exact(and_left _ _ _ right).
 eapply(ArithmeticDevelopedOffsetChildren.open_children _ _ _ _ _ _ _ _ kids);intros J h v0 more data.
 pose proof(and_left _ _ _ data)as et;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 pose proof(and_left _ _ _ (and_right _ _ _ data))as el;unfold tag in el;rewrite !ArithmeticCallSyntax.pair_rename in el.
 pose(targ:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et).
 pose(stamp:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ el)).
 pose proof(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))as walk;rewrite ArithmeticFusedOccurrenceCopyTree.key_ren in walk.
 pose proof(more _ dst0)as dst;rewrite ArithmeticDevelopedObservedNode.atom_ren in dst.
 pose proof(more _ md)as model0;rewrite ArithmeticUniformStampObservers.models_ren in model0.
 pose(chk:=ArithmeticRankedOccurrenceInduction.lift_model _ (grid X) _ _ more(and_left _ _ _ (and_right _ _ _ ready))).
 pose proof(more _ src0)as source0;rewrite ArithmeticRankedRedexProgram.fact_rename in source0.
 apply symmetry;eapply(ArithmeticDevelopedOffsetGrade.from_signed J(ArithmeticSuperdevelopmentSubstitutionInduction.ren h(grid X))
 (ArithmeticSuperdevelopmentSubstitutionInduction.ren h p)_ _ _ _ _ _ _ _ (rename_term h cap)_ (rename_term h xh));
 [exact model0|exact chk|exact source0| |exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more fit)|exact walk].
 eapply ArithmeticFactTransport.transport;[|exact dst];eqs.
Qed.
(** Sweeps of a signed normal application leave its marked occurrence fixed.
    This supplies the offset history above even for a mixed physical path. *)
Theorem history_prices G X n E f x T o p q Q cb P s r v z physical arg j i fl xl cap fg fh xg xh k y lab price
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(signed:derives G(origin X n E f x T o))
 (site:ArithmeticFusedOccurrenceCopyActiveLayer.location G Q p cb P s r false v z physical arg j i fl xl cap fg fh xg xh k y lab price)
 (md:derives G(ArithmeticUniformStampObservers.models p))
 (passes:derives G(ArithmeticLiftedPassStorage.ready p q))
 (first:fits G p n(binary TApp f x)(tag(o 5)(o 10)(o 12)))
 (last:fits G p (Succ(z 1))(binary TApp physical arg)(tag j fl xl))
 (route:derives G(ArithmeticDevelopedQueryPath.path p(vertex n(binary TApp f x)(tag(o 5)(o 10)(o 12)))
                         (vertex(Succ(z 1))(binary TApp physical arg)(tag j fl xl)))):
 derives G(And(Eq xg(o 3))(Eq j(o 5))).
Proof.
 pose(marked:=and_right _ _ _ (and_right _ _ _ signed)).
 pose(payload:=and_left _ _ _ (and_right _ _ _ marked)).
 pose(row0:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ payload))).
 pose(bk:=and_left _ _ _ (and_right _ _ _ ready)).
 pose(W:=grid X).
 pose(offsets:=ArithmeticDevelopedNormalHistory.offsets G p q(W 0)(W 2)(W 3)(W 1)
   n(binary TApp f x)(tag(o 5)(o 10)(o 12))(o 5)Zero(Succ(z 1))(binary TApp physical arg)(tag j fl xl)
   bk row0 md passes first last route).
 exact(signed_prices G X n E f x T o p Q cb P s r v z physical arg j i fl xl cap fg fh xg xh k y lab price
  ready signed site md first last offsets).
Qed.
(** The operator of a normalized signed application is variable-headed.
    This property depends on its raw term and tolerates any physical stamp.
    The type and normality come from the signed judgment itself. *)
Local Abbreviation capacity:=ArithmeticFusedOccurrenceCopySpineDemand.carrier.
Local Abbreviation occurs:=ArithmeticDevelopedQueryPath.path.
Local Lemma inert_operator G X n E f x T o B
 (ck:derives G(conditions(src X)))(signed:derives G(origin X n E f x T o))
 (small:derives G(Le f B)):derives G(ArithmeticFusedOccurrenceCopySpineClosed.inert B f).
Proof.
 pose(typed:=and_left _ _ _ signed). pose(normal:=and_left _ _ _ typed).
 eapply(ArithmeticDevelopedTypedInert.at_product G(src X)n E B f(o 0)(o 1)ck).
 - exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ typed))).
 - exact(ArithmeticFusedZeroHead.first G(src X)ArithmeticBinaryConstructors.AppNode n f x ck normal).
 - exact(ArithmeticJointBetaInputs.source_not_lambda G(src X)n f x ck normal).
 - exact small.
Qed.

Theorem operator_payment G X n E f x T o p q start stamp m u a d g h i j
 (ck:derives G(conditions(src X)))(signed:derives G(origin X n E f x T o))
 (passes:derives G(ArithmeticLiftedPassStorage.ready p q))
 (initial:fits G p start f stamp)(last:fits G p m u a)
 (walk:derives G(occurs p(vertex start f stamp)(vertex m u a)))
 (seen:derives G(row(pars p)d m u a g h)):
 derives G(ArithmeticDevelopedRegionalFiring.payment p m u a i j).
Proof.
 pose(wide:=ArithmeticLiftedPassRows.rank_room G p).
 pose(atom:=inert_operator G X n E f x T o(capacity p)ck signed
   (ArithmeticOrderDeductions.transitive _ _ _ _ (snd(fst initial))wide)).
 apply or_left. eapply ArithmeticFusedOccurrenceCopySpineDemand.offer;[exact seen|].
 exact(ArithmeticDevelopedPathInvariant.along G ArithmeticDevelopedInertPath.predicate p(capacity p)Zero
   start f stamp m u a initial last walk atom
   (ArithmeticDevelopedInertPath.stable G p q(capacity p)passes(ArithmeticOrderDeductions.reflexive _ _))).
Qed.

(** At any later lambda-producing firing of the copied application, its
    initial operator must differ in raw syntax from the original one. The
    initial argument, fee, stamps, and the two source depths are arbitrary. *)
Theorem changed_operator G X n E f x T o p q level copied argument stamp m v b y c
 (ck:derives G(conditions(src X)))(signed:derives G(origin X n E f x T o))
 (passes:derives G(ArithmeticLiftedPassStorage.ready p q))
 (initial:fits G p level(binary TApp copied argument)stamp)(last:fits G p m v b)
 (walk:derives G(occurs p(vertex level(binary TApp copied argument)stamp)(vertex m v b)))
 (firing:derives G(ArithmeticLiftedPassRows.edge p m v b y c))(returned:derives G(head y)):
 derives G(Not(Eq copied f)).
Proof.
 pose(D:=capacity p).
 pose(out:=ArithmeticDevelopedInertPath.excludes G p q D level(binary TApp copied argument)stamp
   m v b y c passes(ArithmeticOrderDeductions.reflexive _ _)initial last walk firing returned).
 pose(cover:=ArithmeticLiftedPassRows.rank_room G p).
 pose(whole:=ArithmeticOrderDeductions.transitive _ _ _ _ (snd(fst initial))cover).
 pose(room:=ArithmeticOrderDeductions.transitive _ _ _ _
   (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticBinaryConstructors.first_bound G TApp copied argument))whole).
 apply imp_intro;eapply imp_elim;[apply under;exact out|].
 eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact whole|].
 eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply symmetry,here|].
 eapply(inert_operator _ X n E f x T o D);[apply under;exact ck|apply under;exact signed|].
 eapply ArithmeticOrderDeductions.left_equality;[apply here|apply under;exact room].
Qed.
(** At the actual registered substitution, the left child's original
    typing is recovered from the parent's registration. Neither an original
    operator judgment nor a physical child-price equality is an input. *)
Theorem registered_change G X Z P w Q U D V T oh th a f x C lab copied arg stamp g h p q n t l u b
 (grant:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U D V T oh th))
 (registered:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w a
   (binary TApp f x)lab(binary TApp copied arg)stamp C g h))
 (passes:derives G(ArithmeticLiftedPassStorage.ready p q))
 (start:fits G p(a 4)(binary TApp copied arg)stamp)(stop:fits G p n t l)
 (walk:derives G(occurs p(vertex(a 4)(binary TApp copied arg)stamp)(vertex n t l)))
 (firing:derives G(ArithmeticLiftedPassRows.edge p n t l u b))(returned:derives G(head u)):
 derives G(Not(Eq copied f)).
Proof.
 eapply(ArithmeticDevelopedRegisteredChildren.at_source G X Z P w Q U D V T oh th a f x C lab
   (binary TApp copied arg)stamp g h _ grant registered).
 intros J k o uf ux bl br more raw label signed children.
 pose proof(more _ grant)as allowed;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in allowed.
 pose proof(more _ walk)as hist;rewrite ArithmeticDevelopedQueryPath.path_ren,
   !ArithmeticFusedOccurrenceCopyTree.key_ren,ArithmeticBinaryConstructors.binary_rename in hist.
 pose proof(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more start)as bs;
   rewrite ArithmeticBinaryConstructors.binary_rename in bs.
 eapply(changed_operator J(ArithmeticSelectedStampWitness.ren k X)(rename_term k(a 0))(rename_term k(a 1))
   (rename_term k f)(rename_term k x)(rename_term k C)o(ArithmeticSuperdevelopmentSubstitutionInduction.ren k p)
   (ArithmeticSuperdevelopmentSubstitutionInduction.ren k q)(rename_term k(a 4))(rename_term k copied)
   (rename_term k arg)(rename_term k stamp)(rename_term k n)(rename_term k t)(rename_term k l)(rename_term k u)(rename_term k b)).
 - EAProofTactics.ProjectField.field allowed.
 - exact signed.
 - pose proof(more _ passes)as ready;rewrite ArithmeticLiftedPassStorage.ready_ren in ready;exact ready.
 - exact bs.
 - exact(ArithmeticDevelopedOffsetContractum.move_bounds _ _ _ _ _ _ _ more stop).
 - exact hist.
 - pose proof(more _ firing)as step;rewrite ArithmeticLiftedPassInvariant.graph_ren in step;exact step.
 - pose proof(more _ returned)as output;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in output;exact output.
Qed.
End ArithmeticDevelopedRegionalOperatorReturn.
Print Assumptions ArithmeticDevelopedRegionalOperatorReturn.from_classifier.
Print Assumptions ArithmeticDevelopedRegionalOperatorReturn.at_retained.
Print Assumptions ArithmeticDevelopedRegionalOperatorReturn.along_argument.
Print Assumptions ArithmeticDevelopedRegionalOperatorReturn.signed_prices.
Print Assumptions ArithmeticDevelopedRegionalOperatorReturn.history_prices.
Print Assumptions ArithmeticDevelopedRegionalOperatorReturn.operator_payment.
Print Assumptions ArithmeticDevelopedRegionalOperatorReturn.changed_operator.
Print Assumptions ArithmeticDevelopedRegionalOperatorReturn.registered_change.
