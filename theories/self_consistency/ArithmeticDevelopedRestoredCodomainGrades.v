(** Compare a retained body's product grades with the original caller's
    result. The outer substitution restores the two children of the operator
    classifier under their respective binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticDevelopedLowerSortReturn ArithmeticFusedCompactDependentFormation
 ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedOperandScene ArithmeticFusedOperandStamp
 ArithmeticFusedSymbolicOffsetRoot ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer
 ArithmeticFusedPathDeclarationRootProduct ArithmeticDevelopedCopiedOperandPrices ArithmeticDevelopedDeclaredComponentGrades ArithmeticFusedZeroHead
 ArithmeticRankStampNodes ArithmeticCapturedBinderRows ArithmeticTypingRowDescent ArithmeticTermTowerBounds ArithmeticOrderDeductions ArithmeticArgumentPruning
 ArithmeticFusedRetainedSelectedDomain ArithmeticDevelopedRestoredClassifierClock ArithmeticDevelopedGapPrice ArithmeticDevelopedCompactPackage ArithmeticDevelopedCertifiedShift
 ArithmeticDevelopedDomainGap ArithmeticDevelopedSelectedLeafClassifier ArithmeticFusedPathDeclarationRecoveredProduct ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticTypingOffsetParameters ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticNormalizedProgram ArithmeticFusedPathDeclarationApplicationSource ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedRestoredCodomainGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticOrderDeductions.ArithmeticOrderDeductions EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rm:=rename_parameters. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation app:=(binary TApp). Local Abbreviation srt:=(unary TSort).
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation res0:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation witness:=ArithmeticDevelopedLowerSortReturn.witness.
Local Abbreviation seen:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation occurs:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Lemma before G X K F T R budget v r n E fn x W o U V L H a i b j parent
 (Q:=obs X)(M:=dst F T R)(res:res0 G Q K M F T R budget v r)(old:derives G(orig X n E fn x W o))
 (cod:derives G(Eq(o 1)(pi U V)))(result:derives G(Eq W(pi L H)))(request:derives G(grades Q n E L H a i b j))
 (past:witness G M parent)(low:derives G(Le(Succ(o 3))parent)):
 derives G(grades M(Succ n)(xt E(o 0))U V a i b j).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res);pose(mq:=and_left _ _ _ cfg);pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(inc0:=ArithmeticFusedPathDeclarationProductRanks.incl res);pose(head:=and_left _ _ _ old).
 assert(tr:derives G(ty Q n E(app fn x)W))by field head.
 assert(tf:derives G(ty Q n E fn(pi(o 0)(o 1))))by field head.
 assert(original:derives G(grades Q n E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by field head.
 pose(fn0:=ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing[n;E;fn;pi(o 0)(o 1)]inc0 tf).
 pose(both:=ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ inc0 original).
 eapply(ArithmeticFusedCompactDependentFormation.from_typing_using G Q M v n E fn x L H(o 0)U V(o 2)(o 3)a i b j parent mq mm
  (ArithmeticFusedPathDeclarationProductRanks.qsize res)(ArithmeticFusedPathDeclarationProductRanks.paid res)(and_left _ _ _ head)).
 - eapply ArithmeticFactTransport.transport;[|exact tr];eqs.
 - pose(same:=ArithmeticBinaryConstructors.binary_equal G TPi _ _ _ _ (eq_reflexivity G(o 0))cod).
   eapply ArithmeticFactTransport.transport;[|exact fn0];eqs.
 - exact(and_left _ _ _ both).
 - exact(ArithmeticRankedLookupInterfaces.copy _ _ _ _ _ _ _ _ _ _ _ inc0 request).
 - exact past.
 - exact low.
Qed.
Theorem at_rows G X K F T R budget v r n k E D arg fn x W o U V L H a i b j parent
 ur domRaw domScript A codRaw codScript B C Y ca ai cb bi
 (Q:=obs X)(M:=dst F T R)(res:res0 G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(old:derives G(orig X(Succ n)E fn x W o))
 (cod:derives G(Eq(o 1)(pi U V)))(result:derives G(Eq W(pi L H)))(request:derives G(grades Q(Succ n)E L H a i b j))
 (past:witness G M parent)(low:derives G(Le(Succ(o 3))parent))
 (sh:derives G(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;arg;ur]))
 (left:derives G(row K n k arg(o 0)domRaw domScript A))(right:derives G(row K(Succ n)(Succ k)ur(o 1)codRaw codScript(pi B C)))
 (my:derives G(models Y))(physical:derives G(grades Y(Succ n)(xt D A)B C ca ai cb bi)):
 derives G(And(Eq i ai)(Eq j bi)).
Proof.
 pose(earlier:=before G X K F T R budget v r(Succ n)E fn x W o U V L H a i b j parent res old cod result request past low).
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res);pose(mq:=and_left _ _ _ cfg);pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(inc0:=ArithmeticFusedPathDeclarationProductRanks.incl res);pose(head:=and_left _ _ _ old).
 assert(op:derives G(ty Q(Succ n)E fn(pi(o 0)(o 1))))by field head.
 assert(original:derives G(grades Q(Succ n)E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by field head.
 pose(dt:=and_left _ _ _ (and_left _ _ _ original));pose(ct:=and_left _ _ _ (and_right _ _ _ original)).
 pose(normal:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res op).
 pose(pieces:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode(Succ n)(o 0)(o 1)mm normal).
 pose(oc:=ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq dt).
 pose(seen0:=and_intro _ _ _ (and_intro _ _ _ dt(and_left _ _ _ pieces))oc).
 pose(typ:=ArithmeticFusedOperandStamp.sorted_at G Q K M F T R budget v r(ord Q)(o 0)n k E D arg(o 2)domRaw domScript A res paid place(reflexive _ _)seen0 left).
 pose(cash:=ArithmeticFusedPathDeclarationProductRanks.paid res);pose(size:=ArithmeticFusedPathDeclarationProductRanks.qsize res).
 pose(normalA:=ArithmeticFusedPathDeclarationSortRanks.normal G K M v n k arg(o 0)domRaw domScript A
  (ArithmeticFusedPathDeclarationProductRanks.compact res)mm(ArithmeticFusedPathDeclarationProductRanks.ksize res)cash left).
 pose(fit:=transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 ct)
  (transitive _ _ _ _ (and_right _ _ _ size)(ArithmeticTermTowerBounds.increasing 1150 G v))).
 pose(price:=and_intro _ _ _ typ(ArithmeticTypedSourceTransfer.numeric _ _ _ _ _ inc0(and_right _ _ _ (and_left _ _ _ original)))).
 pose(child:=ArithmeticFusedOperandScene.extend G Q K M F T R budget v r n k E D arg(o 0)A domRaw domScript ur(srt(o 2))(o 2)(o 3)res place fit dt left sh normalA price).
 eapply(ArithmeticDevelopedCopiedOperandPrices.with_prices G X K F T R budget v r(ord Q)(Succ n)(Succ k)(xt E(o 0))(xt D A)ur(o 1)(o 4)U V codRaw codScript B C Y ca ai cb bi _
  res paid(reflexive _ _)child (and_intro _ _ _ ct(ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq ct))(and_right _ _ _ pieces)cod right my physical).
 intros J f code1 code2 more received;cbn[rename_formula].
 pose proof(more _ earlier)as was;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in was.
 eapply ArithmeticFusedPathDeclarationRootProduct.compare;[apply ArithmeticTypedSourceTransfer.joint;lift more mm conditions_rename|apply ArithmeticTypedSourceTransfer.joint;lift more mq conditions_rename|exact was|exact received].
Qed.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rf:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation prod:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed. Local Abbreviation funded:=ArithmeticDevelopedCompactPackage.funded.
Local Ltac up_eq m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite !ArithmeticBinaryConstructors.binary_rename in z;exact z.
Local Ltac up_gr m h:=let z:=fresh in pose proof(m _ h)as z;rewrite ArithmeticRankedLookupInterfaces.grades_ren in z;try rewrite ArithmeticBinaryConstructors.binary_rename in z;exact z.
Local Ltac common m res paid place old request past low my physical result:=first[
 exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ m res)|lift m paid ArithmeticFusedOperandStamp.row_ren|
 lift m place ArithmeticFusedOperandScene.scene_ren|lift m old ArithmeticOriginalApplicationOccurrences.origin_ren|up_gr m request|
 exact(ArithmeticDevelopedLowerSortReturn.later _ _ _ _ _ m past)|exact(m _ low)|lift m my ArithmeticTypedSourceTransfer.models_rename|up_gr m physical|up_eq m result].
Lemma at_product_row G X K F T R budget v r n k E D arg fn x W o U V L H a i b j parent A B C script Y ca ai cb bi
 (Q:=obs X)(M:=dst F T R)(res:res0 G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(old:derives G(orig X(Succ n)E fn x W o))
 (cod:derives G(Eq(o 1)(pi U V)))(result:derives G(Eq W(pi L H)))(request:derives G(grades Q(Succ n)E L H a i b j))
 (past:witness G M parent)(low:derives G(Le(Succ(o 3))parent))
 (whole:derives G(row K n k arg(pi(o 0)(o 1))(pi A(pi B C))script(pi A(pi B C))))
 (my:derives G(models Y))(physical:derives G(grades Y(Succ n)(xt D A)B C ca ai cb bi)):
 derives G(And(Eq i ai)(Eq j bi)).
Proof.
 eapply(ArithmeticCapturedBinderRows.project G K false n k arg(pi(o 0)(o 1))(o 0)(o 1)(pi A(pi B C))script(pi A(pi B C))_
  (ArithmeticFusedPathDeclarationProductRanks.compact res)(eq_reflexivity _ _)whole).
 intros J f ur ar br da db X0 X1 more raw0 endpoint script0 sh left right;cbn[rename_formula].
 rewrite !ArithmeticBinaryConstructors.binary_rename in endpoint.
 pose(ea:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ endpoint)).
 pose(ec:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ endpoint)).
 eapply(at_rows J(rx f X)(rm f K)(rf f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f n)(rn f k)(rn f E)(rn f D)(rn f arg)(rn f fn)(rn f x)(rn f W)(rr f o)
  (rn f U)(rn f V)(rn f L)(rn f H)(rn f a)(rn f i)(rn f b)(rn f j)(rn f parent)ur ar da(rn f A)br db(rn f B)(rn f C)(rm f Y)(rn f ca)(rn f ai)(rn f cb)(rn f bi)).
 all:try solve[common more res paid place old request past low my physical result|up_eq more cod|exact sh].
 - apply and_intro;[exact(and_left _ _ _ left)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ left)];eqs].
 - apply and_intro;[exact(and_left _ _ _ right)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ right)];eqs].
Qed.
Theorem at_replacement G X K F T R budget v r n k E D arg fn x W o L H a i b j parent A B C Y ca ai cb bi
 (Q:=obs X)(M:=dst F T R)(res:res0 G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r(ord Q)))
 (place:derives G(scene Q F v r n k E D arg))(old:derives G(orig X(Succ n)E fn x W o))
 (replace:derives G(ty Q n D arg(pi A(pi B C))))(weak:derives G(link k(pi A(pi B C))(pi(o 0)(o 1))))
 (cash:derives G(funded v K))(cut:derives G(Le k n))
 (result:derives G(Eq W(pi L H)))(request:derives G(grades Q(Succ n)E L H a i b j))
 (past:witness G M parent)(low:derives G(Le(Succ(o 3))parent))
 (my:derives G(models Y))(physical:derives G(grades Y(Succ n)(xt D A)B C ca ai cb bi)):
 derives G(And(Eq i ai)(Eq j bi)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res);pose(mq:=and_left _ _ _ cfg);pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(size:=ArithmeticFusedPathDeclarationProductRanks.qsize res);pose(fund:=ArithmeticFusedPathDeclarationProductRanks.paid res).
 pose(mk:=ArithmeticFusedPathDeclarationProductRanks.compact res).
 pose(children:=ArithmeticDevelopedDomainGap.identify G k(pi A(pi B C))(pi(o 0)(o 1))A(pi B C)(o 0)(o 1)weak(eq_reflexivity _ _)(eq_reflexivity _ _)).
 pose(product:=ArithmeticDevelopedSelectedLeafClassifier.shifted_product G(Succ k)(pi B C)(o 1)(and_right _ _ _ children)
  (ArithmeticFusedPathDeclarationRecoveredProduct.put _ _ _ _ (eq_reflexivity _ _))).
 eapply(ArithmeticDevelopedRestoredClassifierClock.at_classifier G Q M K v n k D E arg(pi A(pi B C))fn(pi(o 0)(o 1))_ mq mm mk
  (ArithmeticFusedRetainedSelectedDomain.covers _ _ _ _ size fund)(and_right _ _ _ size)cash cut replace ltac:(field(and_left _ _ _ old))weak).
 intros J f script more whole;cbn[rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename in whole.
 pose proof(more _ product)as pro;rewrite ArithmeticFusedPathDeclarationRecoveredProduct.product_ren in pro.
 eapply(ArithmeticFusedPathDeclarationRecoveredProduct.open0 J(rn f(o 1))_ pro).
 intros I g U V next cod;cbn[rename_formula];rewrite !rename_term_comp.
 pose(gf:=fun z=>g(f z));pose(move:=ArithmeticSourceStageSelection.compose _ _ _ _ _ more next).
 pose proof(next _ whole)as step;rewrite ArithmeticCapturedBinderRows.row_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticCapturedBetaEndpoint.model_comp,!rename_term_comp in step.
 rewrite rename_term_comp in cod.
 eapply(at_product_row I(rx gf X)(rm gf K)(rf gf F)(rn gf T)(rn gf R)(rn gf budget)(rn gf v)(rr gf r)(rn gf n)(rn gf k)(rn gf E)(rn gf D)(rn gf arg)(rn gf fn)(rn gf x)(rn gf W)(rr gf o)
 U V(rn gf L)(rn gf H)(rn gf a)(rn gf i)(rn gf b)(rn gf j)(rn gf parent)(rn gf A)(rn gf B)(rn gf C)(rn g script)(rm gf Y)(rn gf ca)(rn gf ai)(rn gf cb)(rn gf bi)).
 all:first[exact cod|exact step|common move res paid place old request past low my physical result].
Qed.
End ArithmeticDevelopedRestoredCodomainGrades.
Print Assumptions ArithmeticDevelopedRestoredCodomainGrades.at_rows.
Print Assumptions ArithmeticDevelopedRestoredCodomainGrades.at_replacement.
