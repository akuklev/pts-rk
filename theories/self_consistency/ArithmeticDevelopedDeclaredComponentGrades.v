(** Match both grades of a product declaration with the actual application read. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticWorkerBodyLabelledLambda ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters
 ArithmeticFusedOperandScene ArithmeticFusedOperandQuery ArithmeticFusedOperandStamp ArithmeticFusedOperandClock ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedPathDeclarationProductWindow
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationProductSource ArithmeticFusedPathDeclarationSortRanks
 ArithmeticProductEndpointTyping ArithmeticCapturedBinderRows ArithmeticCapturedPairedBinders ArithmeticFusedSymbolicTargetWindow ArithmeticTypedSourceTransfer
 ArithmeticTypingRowDescent ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticHereditaryNormalSyntax ArithmeticRankStampNodes
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticSourceModelWitnesses ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticRelativeArgumentPruning ArithmeticTypingInversion ArithmeticRelativeHornCases ArithmeticNormalizedFacts ArithmeticGuardedPlateauDescent
 ArithmeticProjectedBinderWeakening ArithmeticFusedSymbolicReachedSort.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerProductClock ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticRankedLookupInterfaces ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticGreedyClassifierGrades.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedCallerComponentGrades ArithmeticScopeCarrier ArithmeticNormalCallBounds ArithmeticDevelopedClassifierNormal ArithmeticFusedSymbolicRecursiveTyping ArithmeticTypingNormality ArithmeticTypedSourceProductTyping ArithmeticTypingFunctionality ArithmeticFusedPathDeclarationRootProduct ArithmeticFusedComponentApplicationClock.
Module ArithmeticDevelopedDeclaredComponentGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation Oren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation srt:=(unary TSort).
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation src:=ArithmeticFusedPathDeclarationProductSource.fields. Local Abbreviation occ:=ArithmeticFusedPathDeclarationApplicationSource.occurrence.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation key:=ArithmeticGuardedPlateauDescent.key.
Local Abbreviation prior:=ArithmeticFusedOperandQuery.prior. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation fields:=ArithmeticCapturedPairedBinders.fields.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.

Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation tickrow:=ArithmeticFusedOperandStamp.row.
Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.

Local Abbreviation earlier:=ArithmeticDevelopedCallerComponentGrades.earlier.
Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation raw P op xs:=(fact(syntax_table P)(Succ(syntax_bound P))op xs).
Local Abbreviation cmp:=ArithmeticFusedPathDeclarationRootProduct.compare.
Local Abbreviation app:=(binary TApp).

Lemma normal_type G Q K N F T R budget v r n D fn A
 (res:sup G Q K N F T R budget v r)(type0:derives G(ty Q n D fn A)):
 derives G(nf(dst F T R)n A).
Proof.
 pose(rd:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 exact(ArithmeticDevelopedClassifierNormal.fixed G Q(dst F T R)v n D fn A(and_left _ _ _ rd)(and_left _ _ _ (and_right _ _ _ rd))
 (ArithmeticFusedPathDeclarationProductRanks.qsize res)(ArithmeticFusedPathDeclarationProductRanks.paid res)type0).
Qed.

Lemma occurrence_equal G Q j n C E t s T (ctx:derives G(Eq C E))(subj:derives G(Eq t s))
 (old:derives G(occ Q j n C t T)):derives G(occ Q j n E s T).
Proof.
 apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ old)];eqs.
 - eapply(ArithmeticGuardedPlateauDescent.recurred G Q j(key n C t T)(key n E s T));[eapply ArithmeticFactTransport.call_equal;eqs|exact(and_right _ _ _ old)].
Qed.
Lemma grades_at_output G M n D a b l h ca i cb j (shape:derives G(Eq(pi a b)(pi l h)))
 (pair:derives G(grades M n D a b ca i cb j)):derives G(grades M n D l h ca i cb j).
Proof.
 pose(x:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ shape);pose(y:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ shape).
 pose(env:=ArithmeticBinaryConstructors.binary_equal G GExtend D a D l(eq_reflexivity _ D)x).
 apply and_intro;apply and_intro.
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_left _ _ _ pair))];eqs.
 - exact(and_right _ _ _ (and_left _ _ _ pair)).
 - eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ pair))];eqs.
 - exact(and_right _ _ _ (and_right _ _ _ pair)).
Qed.

Lemma at_cutoff G Q K N F T R budget v r prev n k C D x U B X a i b j c cv raw0 script L H
 (res:sup G Q K N F T R budget v r)(prior:derives G(tickrow Q K N F v r prev))(fit:derives G(Le prev(ord Q)))
 (geo:derives G(scene Q F v r n k C D x))
 (source:derives G(src Q N prev(Succ n)C U B X a i b j c cv))
 (read0:derives G(row K n k x(pi U B)raw0 script(pi L H))):
 derives G(grades(dst F T R)n D L H a i b j).
Proof.
 eapply(ArithmeticCapturedPairedBinders.one G K false n k x(pi U B)U B raw0 script(pi L H)_
   (ArithmeticFusedPathDeclarationProductRanks.compact res)(eq_reflexivity _ _)read0).
 intros J f p more children;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose proof(and_left _ _ _ (and_right _ _ _ children))as ends;rewrite ArithmeticBinaryConstructors.binary_rename in ends.
 eapply(grades_at_output J _ (rn f n)(rn f D)(p 5)(p 6)(rn f L)(rn f H)(rn f a)(rn f i)(rn f b)(rn f j)(symmetry _ _ _ ends)).
 eapply(ArithmeticDevelopedCallerComponentGrades.at_rows J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)
 (rn f prev)(rn f n)(rn f k)(rn f C)(rn f D)(rn f x)(rn f U)(rn f B)(rn f X)(rn f a)(rn f i)(rn f b)(rn f j)(rn f c)(rn f cv)(p 0)(p 1)(p 3)(p 5)(p 2)(p 4)(p 6)).
 - exact(ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 - lift more prior ArithmeticFusedOperandStamp.row_ren.
 - lift more geo ArithmeticFusedOperandScene.scene_ren.
 - exact(more _ fit).
 - lift more source ArithmeticFusedPathDeclarationProductSource.fields_ren.
 - field children.
 - field children.
 - field children.
Qed.
Definition at_read G Q K N F T R budget v r prev n :=
 at_cutoff G Q K N F T R budget v r prev n Zero.
Lemma source_grades G Q N prev n C U B X a i b j c cv (src0:derives G(src Q N prev n C U B X a i b j c cv)):
 derives G(grades Q n C U B a i b j).
Proof.
 assert(dom:derives G(occ Q prev n C U(srt a)))by field src0.
 assert(cod:derives G(occ Q prev(Succ n)(xt C U)B(srt b)))by field src0.
 apply and_intro;apply and_intro;first[exact(and_left _ _ _ dom)|exact(and_left _ _ _ cod)|field src0].
Qed.

Lemma at_codomain G Q K F T R budget v r parent pred n C D x U B code raw0 script L H
 Y aa ai bb bi Z ea ei eb ej
 (M:=dst F T R)(res:sup G Q K M F T R budget v r)(past:derives G(earlier Q K M F v r parent))
 (ord0:derives G(Le pred parent))(fit:derives G(Le pred(ord Q)))
 (geo:derives G(scene Q F v r n Zero C D x))
 (actual:derives G(occ Q pred(Succ n)C(pi U B)(srt code)))(norm:derives G(nf M(Succ n)(pi U B)))
 (rd:derives G(row K n Zero x(pi U B)raw0 script(pi L H)))
 (my:derives G(models Y))(ms:derives G(models Z))
 (before0:derives G(grades Y(Succ n)C U B aa ai bb bi))(after0:derives G(grades Z n D L H ea ei eb ej)):
 derives G(And(Eq ei ai)(Eq ej bi)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose(mq:=and_left _ _ _ cfg);pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 eapply(ArithmeticDevelopedCallerProductClock.at_product_in G Q M pred(Succ n)C(pi U B)(srt code)U B _ mq mm fit
 (ArithmeticFusedPathDeclarationApplicationSource.together _ _ _ _ _ _ _ _ actual norm)(eq_reflexivity _ _)).
 intros J f prev a i b j c cv more ages fields0;cbn[rename_formula rename_term].
 pose(M1:=rename_parameters f M);pose(Q1:=rename_parameters f Q).
 pose proof(more _ past)as prefix;rewrite ArithmeticDevelopedCallerComponentGrades.earlier_ren in prefix.
 pose(strict:=left_equality _ _ _ _ ages(more _ ord0)).
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ prefix strict)as prior0;rewrite ArithmeticFusedOperandStamp.inst_row in prior0.
 assert(age:derives J(Le prev(ord Q1)))by(eapply ArithmeticCallBounds.forget_successor;eapply left_equality;[exact ages|exact(more _ fit)]).
 pose(res1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 pose proof(more _ rd)as run;rewrite ArithmeticCapturedBinderRows.row_ren,!ArithmeticBinaryConstructors.binary_rename in run.
 pose(copied:=at_read J Q1(rename_parameters f K)M1(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)prev(rn f n)(rn f C)(rn f D)(rn f x)(rn f U)(rn f B)
 _ a i b j c cv(rn f raw0)(rn f script)(rn f L)(rn f H)res1 prior0 age ltac:(lift more geo ArithmeticFusedOperandScene.scene_ren)fields0 run).
 pose(original:=source_grades _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fields0).
 pose(before1:=cmp _ Q1(rename_parameters f Y) _ _ _ _ _ _ _ _ _ _ _ _
 (ArithmeticTypedSourceTransfer.joint _ _ ltac:(lift more mq conditions_rename))ltac:(lift more my ArithmeticTypedSourceTransfer.models_rename)original ltac:(lift more before0 ArithmeticRankedLookupInterfaces.grades_ren)).
 pose(after1:=cmp _ (rename_parameters f Z)M1 _ _ _ _ _ _ _ _ _ _ _ _
 ltac:(lift more ms ArithmeticTypedSourceTransfer.models_rename)(ArithmeticTypedSourceTransfer.joint _ _ ltac:(lift more mm conditions_rename))
 ltac:(lift more after0 ArithmeticRankedLookupInterfaces.grades_ren)copied).
 apply and_intro;eapply transitivity;first[exact(and_left _ _ _ after1)|exact(and_left _ _ _ before1)|exact(and_right _ _ _ after1)|exact(and_right _ _ _ before1)].
Qed.

Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation settings_model:=ArithmeticSelectedStampWitness.obs.

Theorem at_occurrence G X F T R budget v r tick n D fn x L H o U B
 Y aa ai bb bi Z ea ei eb ej
 (Q:=settings_model X)(M:=dst F T R)(res:sup G Q Q M F T R budget v r)
 (past:derives G(earlier Q Q M F v r tick))(fit:derives G(Le tick(ord Q)))
 (node:derives G(obs Q Q tick n D(app fn x)(pi L H)))
 (original:derives G(origin X n D fn x(pi L H)o))(literal:derives G(Eq(o 1)(pi U B)))
 (geo:derives G(scene Q F v r n Zero(xt D(o 0))D x))
 (my:derives G(models Y))(ms:derives G(models Z))
 (before0:derives G(grades Y(Succ n)(xt D(o 0))U B aa ai bb bi))(after0:derives G(grades Z n D L H ea ei eb ej)):
 derives G(And(Eq ei ai)(Eq ej bi)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose(mq:=and_left _ _ _ cfg);pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(parts:=and_left _ _ _ (and_right _ _ _ original)).
 assert(fn0:derives G(ty Q n D fn(pi(o 0)(o 1))))by field parts.
 assert(raw1:derives G(raw Q Substitute[Zero;x;o 1;o 6]))by field parts.
 assert(read0:derives G(row Q n Zero x(pi U B)(o 6)(o 7)(pi L H))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact raw1];eqs|field parts]. }
 pose(normal:=normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res fn0).
 pose(domain:=and_right _ _ _ (ArithmeticTypedSourceProductTyping.normal_children _ _ _ _ _ mm normal)).
 assert(nf0:derives G(nf M(Succ n)(pi U B)))by(eapply ArithmeticFactTransport.transport;[|exact domain];eqs).
 eapply(ArithmeticFusedComponentApplicationClock.at_occurrence G Q Q tick n D(app fn x)(pi L H)fn x _ mq mq fit node(eq_reflexivity G _)).
 intros J f pred ann cod ca av cb bv t h script ext ages lines;cbn [rename_formula].
 pose(Q1:=rename_parameters f Q);pose(M1:=rename_parameters f M).
 pose proof(ext _ fn0)as declared;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in declared.
 pose(physical:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ lines))).
 pose(cfg1:=ltac:(lift ext mq conditions_rename):derives J(conditions Q1)).
 pose(eq0:=ArithmeticTypingFunctionality.type_unique J(normal_bound Q1)(syntax_bound Q1)(syntax_table Q1)(normal_table Q1)(rn f n)(rn f D)(rn f fn)
 (pi ann cod)(pi(rn f(o 0))(rn f(o 1)))(original_model _ _ cfg1)(normal_model _ _ cfg1)physical declared).
 pose(ea0:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq0);pose(eb0:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq0).
 pose proof(ext _ literal)as lit;cbn[rename_formula]in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit.
 assert(prev:derives J(occ Q1 pred(Succ(rn f n))(xt(rn f D)ann)cod(srt cb)))by field lines.
 pose(old:=occurrence_equal _ _ _ _ _ _ _ _ _ (ArithmeticBinaryConstructors.binary_equal J GExtend _ _ _ _(eq_reflexivity _ _)ea0)
 (transitivity _ _ _ _ eb0 lit)prev).
 pose(res1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ ext res).
 eapply(at_codomain J Q1 Q1(Oren f F)(rn f T)(rn f R)(rn f budget)(rn f v)(rr f r)(rn f tick)pred(rn f n)(xt(rn f D)(rn f(o 0)))(rn f D)(rn f x)
 (rn f U)(rn f B)cb(rn f(o 6))(rn f(o 7))(rn f L)(rn f H)(rename_parameters f Y)(rn f aa)(rn f ai)(rn f bb)(rn f bi)
 (rename_parameters f Z)(rn f ea)(rn f ei)(rn f eb)(rn f ej)res1).
 - lift ext past ArithmeticDevelopedCallerComponentGrades.earlier_ren.
 - eapply right_equality;[apply symmetry;exact ages|apply ArithmeticOrderDeductions.successor_right,reflexive].
 - eapply ArithmeticCallBounds.forget_successor;eapply left_equality;[exact ages|exact(ext _ fit)].
 - pose proof(ext _ geo)as g;rewrite ArithmeticFusedOperandScene.scene_ren,ArithmeticBinaryConstructors.binary_rename in g;exact g.
 - exact old.
 - pose proof(ext _ nf0)as g;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in g;exact g.
 - pose proof(ext _ read0)as g;rewrite ArithmeticCapturedBinderRows.row_ren,!ArithmeticBinaryConstructors.binary_rename in g;exact g.
 - lift ext my ArithmeticTypedSourceTransfer.models_rename.
 - lift ext ms ArithmeticTypedSourceTransfer.models_rename.
 - pose proof(ext _ before0)as g;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in g;exact g.
 - lift ext after0 ArithmeticRankedLookupInterfaces.grades_ren.
Qed.
Theorem at_application G X F T R budget v r n D fn x L H o U B Y aa ai bb bi Z ea ei eb ej
 (Q:=settings_model X)(M:=dst F T R)(res:sup G Q Q M F T R budget v r)(past:derives G(earlier Q Q M F v r(ord Q)))
 (original:derives G(origin X n D fn x(pi L H)o))(literal:derives G(Eq(o 1)(pi U B)))
 (geo:derives G(scene Q F v r n Zero(xt D(o 0))D x))
 (my:derives G(models Y))(ms:derives G(models Z))
 (before0:derives G(grades Y(Succ n)(xt D(o 0))U B aa ai bb bi))(after0:derives G(grades Z n D L H ea ei eb ej)):
 derives G(And(Eq ei ai)(Eq ej bi)).
Proof.
 pose(node:=and_left _ _ _ original);pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 eapply(at_occurrence G X F T R budget v r(ord Q)n D fn x L H o U B Y aa ai bb bi Z ea ei eb ej res past(reflexive _ _));[|exact original|exact literal|exact geo|exact my|exact ms|exact before0|exact after0].
 apply ArithmeticFusedSymbolicRecursiveTyping.initial;[exact mq|apply and_intro;field node].
Qed.

End ArithmeticDevelopedDeclaredComponentGrades.
Print Assumptions ArithmeticDevelopedDeclaredComponentGrades.at_read.
Print Assumptions ArithmeticDevelopedDeclaredComponentGrades.at_codomain.
Print Assumptions ArithmeticDevelopedDeclaredComponentGrades.at_application.
