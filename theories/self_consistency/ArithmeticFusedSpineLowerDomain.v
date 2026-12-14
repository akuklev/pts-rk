(** Compare the actual domain read of a returned product with its original
    formation, at a strict predecessor of the caller's domain grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticFusedLowerSortSubstitution ArithmeticFusedSortGradeInduction ArithmeticNeutralClassifierReadback ArithmeticCapturedBinderRows ArithmeticFusedZeroHead
 ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness
 ArithmeticRankedLookupInterfaces ArithmeticFusedPathDeclarationSquarePrice ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticWorkerBodyLabelledLambda ArithmeticFactTransport ArithmeticGreedyClassifierGrades ArithmeticFusedCompactVariableOrigin ArithmeticDevelopedClassifierNormal
 ArithmeticRankStampNodes ArithmeticNaturalCodeEnvelope ArithmeticVariableEndpointTyping ArithmeticNumericEnvelopes ArithmeticFusedZeroBinderPrice
 ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticDiscreteOrder ArithmeticFusedSpineProductFormation ArithmeticFusedSpineRigidFormation
 ArithmeticFusedSpineVariableDomain ArithmeticFusedRetainedSelectedDomain ArithmeticFusedMarkedCallerReturn ArithmeticMaximumFunctionality ArithmeticParallelPassBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedLowerSortReturn.
Module ArithmeticFusedSpineLowerDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation recpt M:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound M)(syntax_table M)(normal_bound M)(normal_table M)).
Local Abbreviation size:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation funds:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation prior:=ArithmeticFusedSortGradeInduction.prior. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Opaque iterate.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma domain_read G M n y T U V x h L H (mm:derives G(conditions M))(shape:derives G(Eq T(pi U V)))
 (read:derives G(row M n Zero y T x h(pi L H))):derives G(recpt M n y U L).
Proof.
 eapply(ArithmeticCapturedBinderRows.project G M false n Zero y T U V x h(pi L H)_ mm shape read).
 intros J f raised a b dl dr P Q m ex ef eh sh left right.
 rewrite ArithmeticNeutralClassifierReadback.receipt_ren,ArithmeticBinaryConstructors.binary_rename in *.
 pose(e:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ef).
 eapply ArithmeticNeutralClassifierReadback.close;[exact(and_left _ _ _ left)|].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ left)];repeat first[split|exact tt|apply eq_reflexivity|apply symmetry;exact e].
Qed.

Lemma numeral G M v c i (mm:derives G(conditions M))(space:derives G(Le(iterate 128 v)(syntax_bound M)))
 (number:derives G(num M c i))(bound:derives G(Le i v)):derives G(Le c(iterate 128 v)).
Proof.
 pose(pc:=ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticNumericEnvelopes.head_limit_subst eq_refl G v v(reflexive _ _)).
 assert(head:derives G(Le(ArithmeticNumericEnvelopes.head_limit v)(syntax_bound M))).
 { eapply transitive;[exact pc|eapply transitive;[apply height_monotone;exact ArithmeticVariableEndpointTyping.price_height|exact space]]. }
 pose(en:=ArithmeticNaturalCodeEnvelope.bounded G _ _ c i v(original_model _ _ mm)head number bound).
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact en|]].
 eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticVariableEndpointTyping.numeral_sub eq_refl G v v(reflexive _ _))|].
 apply height_monotone;exact ArithmeticVariableEndpointTyping.numeral_height.
Qed.

Theorem price_using G X M v n D f y L H o U V c i d k rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (before:derives G(sorted M(Succ n)(xt D(o 0))U c i))(after:derives G(sorted(obs X)n D L d k))
 (ib:derives G(Le i(o 5)))(ih:ArithmeticDevelopedLowerSortReturn.witness G M rank)(strict:derives G(Le(Succ(o 3))rank)):
 derives G(And(Eq c d)(Eq i k)).
Proof.
 pose(Q:=obs X). pose(mq:=and_left _ _ _ mx). pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source G Q M mq mm(ArithmeticFusedRetainedSelectedDomain.covers G Q M v sq paid)).
 pose(parts:=and_left _ _ _ (and_right _ _ _ source)).
 assert(arg0:derives G(ty Q n D y(o 0)))by field parts.
 pose(bound:=fun j=>transitive _ _ _ _ (ArithmeticRankStampNodes.visible G Q n D y(o 0)j arg0)(and_right _ _ _ sq)).
 assert(arg:derives G(typed M n D y(o 0))).
 { apply and_intro;[exact(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing _ incl arg0)|].
   eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal _ incl).
   exact(and_right _ _ _ (ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.AppNode n f y mq(and_left _ _ _ (and_left _ _ _ source)))). }
 assert(an:derives G(sorted M n D(o 0)(o 2)(o 3))).
 { apply ArithmeticGreedyClassifierGrades.lift_sort with (P:=Q);[exact incl|apply and_intro;field parts]. }
 pose(whole:=ArithmeticDevelopedClassifierNormal.fixed G Q M v n D f(pi(o 0)(o 1))mq mm sq paid ltac:(field parts)).
 pose(children:=ArithmeticFusedZeroHead.children G M ArithmeticBinaryConstructors.PiNode n(o 0)(o 1)mm whole).
 assert(product:derives G(nf M(Succ n)(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ children)];eqs).
 pose(normal:=ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.PiNode(Succ n)U V mm product).
 assert(receipt:derives G(recpt M n y U L)).
 { eapply(domain_read G M n y(o 1)U V(o 6)(o 7)L H mm shape);apply and_intro.
   - eapply(ArithmeticTypedSourceTransfer.numeric G Q M Substitute _ incl);field parts.
   - eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.ReadN _ incl);field parts. }
 assert(nb:derives G(num Q(o 4)(o 5)))by field parts.
 pose(nv:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound G _ _ Natural [o 4;o 5] 1 nb))(and_left _ _ _ sq)).
 pose(w:=iterate 128 v).
 assert(hs:derives G(Le w(syntax_bound M)))by(eapply transitive;[apply(height_monotone 128 3413);lia|field paid]).
 pose(cc:=numeral G M v c i mm hs(and_right _ _ _ before)(transitive _ _ _ _ ib nv)).
 eapply(ArithmeticDevelopedLowerSortReturn.compare G M w n D y(o 0)U L(o 2)(o 3)c i d k rank mm).
 - unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|field paid].
 - unfold w;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 3413);lia|field paid].
 - eapply transitive;[exact(bound 0)|apply increasing].
 - eapply transitive;[exact(bound 1)|apply increasing].
 - eapply transitive;[exact(bound 2)|apply increasing].
 - eapply transitive;[exact(bound 3)|apply increasing].
 - exact cc.
 - exact an.
 - exact(and_left _ _ _ children).
 - exact arg.
 - apply and_intro;[exact(and_left _ _ _ before)|exact normal].
 - exact(and_right _ _ _ before).
 - exact receipt.
 - eapply(ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.PiNode n L H mm).
   eapply(ArithmeticDevelopedClassifierNormal.fixed G Q M v n D(binary TApp f y)(pi L H)mq mm sq paid);field(and_left _ _ _ source).
 - exact(ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ incl after).
 - exact ih.
 - exact strict.
Qed.
Theorem price G X M v n D f y L H o U V c i d k rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (before:derives G(sorted M(Succ n)(xt D(o 0))U c i))(after:derives G(sorted(obs X)n D L d k))
 (ib:derives G(Le i(o 5)))(ih:derives G(prior M rank))(strict:derives G(Le(Succ(o 3))rank)):
 derives G(And(Eq c d)(Eq i k)).
Proof. eapply(price_using G X M v n D f y L H o U V c i d k rank);first[exact(ArithmeticDevelopedLowerSortReturn.BySort ih)|assumption]. Qed.
Theorem both G X M v n D f y L H o U V ca k cb j rank
 (mx:derives G(ready X))(mm:derives G(conditions M))(sq:derives G(size(obs X)v))(paid:derives G(funds v M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi U V)))
 (after:derives G(grades(obs X)n D L H ca k cb j))(ih:derives G(prior M rank))
 (lower:derives G(Le(Succ(o 3))rank))(strict:derives G(Le(Succ(Succ k))(o 5))):
 derives G(grades M(Succ n)(xt D(o 0))U V ca k cb j).
Proof.
 pose(space:=ArithmeticFusedRetainedSelectedDomain.covers G (obs X) M v sq paid).
 pose(max0:=ArithmeticFusedSpineRigidFormation.maximum G X n D f y L H o ca k cb j mx source after).
 pose(tail0:=ArithmeticFusedSpineVariableDomain.dominant _ _ _ _ max0 strict).
 eapply(ArithmeticFusedSpineProductFormation.certify_by G X M n D f y L H o U V ca k cb j mx mm space source shape after).
 intros J g a i b l m parts cost.
 pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(m _ shape)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 pose proof(m _ after)as out;rewrite ArithmeticRankedLookupInterfaces.grades_ren in out.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 pose(bound:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ cfg)cost).
 pose(pr:=price J (ArithmeticSelectedStampWitness.ren g X)(rename_parameters g M)(rn g v)(rn g n)(rn g D)(rn g f)(rn g y)(rn g L)(rn g H)
   (ArithmeticParallelPassBounds.acted g o)(rn g U)(rn g V)a i(rn g ca)(rn g k)(rn g rank)
   ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)cfg ltac:(lift m sq ArithmeticFusedPathDeclarationSquarePrice.bounds_ren)
   ltac:(lift m paid ArithmeticFusedPathDeclarationSquarePrice.radius_ren)src e(and_left _ _ _ parts)(and_left _ _ _ out)
   (ArithmeticCallBounds.forget_successor _ _ _ (and_left _ _ _ bound))ltac:(lift m ih ArithmeticFusedSortGradeInduction.prior_ren)(m _ lower)).
 pose(eq0:=and_right _ _ _ pr).
 assert(hi:derives J(Le(Succ(Succ i))(rn g(o 5))))by(eapply left_equality;[apply successor,successor,symmetry;exact eq0|exact(m _ strict)]).
 apply and_intro;[apply symmetry;exact eq0|eapply transitivity;[apply symmetry;exact(m _ tail0)|exact(ArithmeticFusedSpineVariableDomain.dominant _ _ _ _ bound hi)]].
Qed.
End ArithmeticFusedSpineLowerDomain.
Print Assumptions ArithmeticFusedSpineLowerDomain.price.
Print Assumptions ArithmeticFusedSpineLowerDomain.both.
