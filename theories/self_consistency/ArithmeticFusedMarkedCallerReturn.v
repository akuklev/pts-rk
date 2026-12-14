(** The physical caller and the returned row can use distinct operands on
    a single greedy history. Recover both component formation judgments in
    the returned checker, at the sort codes carried by the original caller. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticSourceStageSelection
 ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticGreedyClassifierGrades ArithmeticGreedyProductGrades
 ArithmeticGreedyBetaInterfaces ArithmeticDevelopedClassifierGrades ArithmeticDevelopedOperandComparison ArithmeticProjectedRawInput
 ArithmeticFusedMarkedCalleeGrades ArithmeticFusedMarkedCalleeHistory ArithmeticFusedMarkedOperandSweep ArithmeticCapturedLowerEntry
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticBetaProductTyping ArithmeticTypedSourceProductTyping
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicReadProduct ArithmeticFusedSymbolicClassifierHead
 ArithmeticFusedSymbolicFiringProduct ArithmeticNormalHistorySyntax ArithmeticDomainSyntax ArithmeticBoundedDigits
 ArithmeticLambdaWorkerProfile ArithmeticCapturedLiteralEntry ArithmeticFusedHigherReturnCost ArithmeticSourceBinderOffsets
 ArithmeticFusedOuterSourceSelect ArithmeticSourceTypedEndpoint ArithmeticSelectedStampWitness ArithmeticFusedSelectedProductFrame
 ArithmeticFusedCompactVariableOrigin ArithmeticTypedSourceTransfer ArithmeticCapturedDependentApplication ArithmeticFusedSymbolicDeclarationRead
 ArithmeticDiscreteOrder ArithmeticTermTowerBounds ArithmeticBoundedDigitSubstitution ArithmeticNormalHistoryConstructors
 ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticFusedZeroSelection ArithmeticScopeCarrier
 ArithmeticAuxiliaryScope ArithmeticNormalizedProgram ArithmeticAdditionCancellation.
Module ArithmeticFusedMarkedCallerReturn.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort). Local Abbreviation raw P o xs:=(fact (syntax_table P)(Succ (syntax_bound P))o xs).
Local Abbreviation caller:=ArithmeticGreedyBetaInterfaces.interface. Local Abbreviation prod:=ArithmeticFusedSymbolicReadProduct.product.
Local Abbreviation adv:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation result:=ArithmeticFusedMarkedCalleeHistory.answer.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation ret:=ArithmeticFusedMarkedCalleeGrades.return_to.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Ltac same:=repeat first [split|apply eq_reflexivity|exact tt|assumption].

Lemma formation G P R Q n D a b ca i cb j c k
 (mp:derives G (conditions P))(mr:derives G (conditions R))(mq:derives G (conditions Q))
 (left:derives G (sorted P n D a ca i))(right:derives G (sorted R (Succ n)(xt D a)b cb j))
 (normal:derives G (nf Q n (pi a b)))(typed:derives G (ty Q n D (pi a b)(srt c)))
 (number:derives G (raw Q Natural [c;k])):derives G (grades Q n D a b ca i cb j).
Proof.
 eapply (ArithmeticBetaProductTyping.at_sort G Q n D a b (srt c)c k _ mq normal typed (eq_reflexivity _ _) number).
 intros J f da u db v m parts;rewrite ArithmeticRankedLookupInterfaces.grades_ren.
 pose (Q1:=rename_parameters f Q). pose (mm:=ltac:(lift m mq conditions_rename):derives J (conditions Q1)).
 assert (la:derives J (sorted Q1 (rn f n)(rn f D)(rn f a)da u)) by (apply and_intro;field parts).
 assert (rb:derives J (sorted Q1 (Succ(rn f n))(xt(rn f D)(rn f a))(rn f b)db v)) by (apply and_intro;field parts).
 pose proof (m _ left) as l0;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in l0.
 pose proof (m _ right) as r0;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename in r0.
 pose (pa:=ltac:(lift m mp conditions_rename):derives J (conditions (rename_parameters f P))).
 pose (pr:=ltac:(lift m mr conditions_rename):derives J (conditions (rename_parameters f R))).
 apply and_intro.
 - eapply ArithmeticFusedMarkedCalleeGrades.identify_sort;[exact pa|exact mm|exact l0|exact la|].
   eapply ArithmeticGreedyClassifierGrades.agree;[exact pa|exact mm|apply eq_reflexivity|exact l0|exact la].
 - eapply ArithmeticFusedMarkedCalleeGrades.identify_sort;[exact pr|exact mm|exact r0|exact rb|].
   eapply ArithmeticGreedyClassifierGrades.agree;[exact pr|exact mm|apply eq_reflexivity|exact r0|exact rb].
Qed.

Local Abbreviation domcode c:= (ArithmeticGreedyBetaInterfaces.domain_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Local Abbreviation codcode c:= (ArithmeticGreedyBetaInterfaces.body_sort _ _ _ _ _ _ _ _ _ _ _ _ _ c).
Definition interface_up G q n D A B price L a b i j
 (c:caller G q n D A B (pi a b)price L a b i j) J f (m:mv G J f):
 caller J (ren f q)(rn f n)(rn f D)(rn f A)(rn f B)(pi (rn f a)(rn f b))(rn f price)(rn f L)(rn f a)(rn f b)(rn f i)(rn f j).
Proof.
 destruct c as [frame walk P p sa k H d R r sb l I e].
 refine (ArithmeticGreedyBetaInterfaces.Interface _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  (rename_parameters f P)(ren f p)(rn f sa)(rn f k)(rn f H) _
  (rename_parameters f R)(ren f r)(rn f sb)(rn f l)(rn f I) _).
 - lift m frame ArithmeticParallelPassObservation.frame_rename.
 - pose proof (m _ walk) as w;rewrite ArithmeticNormalHistorySyntax.history_rename,!ArithmeticBinaryConstructors.binary_rename in w;exact w.
 - exact (ArithmeticGreedyProductGrades.move_read _ _ _ _ _ _ _ _ _ _ _ _ _ m d).
 - pose proof (ArithmeticGreedyProductGrades.move_read _ _ _ _ _ _ _ _ _ _ _ _ _ m e) as v;rewrite ArithmeticBinaryConstructors.binary_rename in v;exact v.
Defined.

Theorem at_digit G Q q s body x h y e original old new U t A C price terminal dom cod sh root a b r I av bv v len L j
 (mq:derives G(conditions Q))(fr0:derives G(fr q))(sx:sc G (s 0)original)(sb:sc G (Succ(s 0))(s 4))
 (ad:adv G (s 0)(s 4)original old new)(path:prod G (s 0)U t A C price old terminal dom cod sh)
 (src:caller G root (s 0)(s 1)dom cod(pi a b)r I a b av bv)
 (history:derives G(hist(q 0)(q 5)(s 0)original v len L))(idx:derives G(Le j len))
 (named:derives G(ArithmeticBoundedDigits.digitF L(Succ(q 0))j(s 2)))
 (call:derives G(row Q s body x h y e)):
 derives G (And (Eq (s 6)(pi a b)) (And (grades Q (s 0)(s 1)a b (domcode src)av(codcode src)bv)
   (raw Q Maximum [Succ av;bv;s 10]))).
Proof.
 pose (cmp:=ArithmeticDevelopedOperandComparison.callee_row G Q q s body x h y e original old new U t A C price terminal dom cod sh root
   a b r I av bv v len L j mq fr0 sx sb ad path src history idx named call).
 pose (shape:=and_left _ _ _ cmp).
 pose (target:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ call))))).
 destruct src as [frame walk P p sa k H [mp fp np fa hp] R o sb0 k1 H1 [mr fo no fb ho]].
 apply and_intro;[exact shape|apply and_intro;[|exact (and_right _ _ _ cmp)]].
 eapply (formation G P R Q (s 0)(s 1)a b sa av sb0 bv (s 9)(s 10) mp mr mq fa fb).
 - eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ target)];same.
 - eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ target)];same.
 - field call.
Qed.
(** The operand authenticated by the row is the final digit of this caller
    history. Its length is an EA term, and the caller uses its initial value. *)
Theorem from_history G q s body original old new U t A C price terminal dom cod sh root a b r I av bv len L Z
 (fr0:derives G(fr q))(sx:sc G (s 0)original)(sb:sc G (Succ(s 0))(s 4))
 (ad:adv G (s 0)(s 4)original old new)(path:prod G (s 0)U t A C price old terminal dom cod sh)
 (src:caller G root (s 0)(s 1)dom cod(pi a b)r I a b av bv)
 (history:derives G(hist(q 0)(q 5)(s 0)original (s 2) len L))
 (go:ret G s (domcode src) av (codcode src) bv Z):result G s body Z.
Proof.
 intros J f Q x h y e m mq call typed0.
 pose (src1:=interface_up _ _ _ _ _ _ _ _ _ _ _ _ src J f m).
 pose (ad1:=ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m ad).
 pose (path1:=ArithmeticFusedSymbolicClassifierHead.product_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ m path).
 pose proof (m _ history) as walk;rewrite ArithmeticNormalHistorySyntax.history_rename in walk.
 pose (match0:=at_digit J Q (ren f q)(act f s)(rn f body)x h y e(rn f original)(rn f old)(rn f new)
   (rn f U)(rn f t)(rn f A)(rn f C)(rn f price)(rn f terminal)(rn f dom)(rn f cod)(rn f sh)(ren f root)
   (rn f a)(rn f b)(rn f r)(rn f I)(rn f av)(rn f bv)(rn f (s 2))(rn f len)(rn f L)Zero
   mq ltac:(lift m fr0 ArithmeticParallelPassObservation.frame_rename)
   (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sx) (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)
   ad1 path1 src1 walk (zero _ _) (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ walk) call).
 eapply (go J f Q (rn f a)(rn f b) m mq);[exact (and_left _ _ _ match0)| |exact (and_right _ _ _ (and_right _ _ _ match0))].
 pose (both:=and_left _ _ _ (and_right _ _ _ match0)).
 destruct src as [frame walk0 P p sa k H d R o sb0 k1 H1 d1];exact both.
Qed.

Local Abbreviation one:=(Succ Zero). Local Abbreviation slot:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation edge:=ArithmeticParallelPassObservation.actual. Local Abbreviation fire:=ArithmeticFusedMarkedOperandSweep.firing.
Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room. Local Abbreviation input:=ArithmeticSourceBinderOffsets.input.
Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.

(** Both the row and the two original formation codes come from the firing.
    No terminal read, return typing or component reference is supplied. *)
Theorem firing G P N p q obs v n D A body C x y ca i cb j au az u z
 old new U t F H price terminal dom cod sh root a b count I av bv Z
 (s:=slot n D y A C u z ca i cb j)
 (mp:derives G(conditions P))(paid:derives G(room N v))(bs:derives G(Le (syntax_bound P)v))(bn:derives G(Le (normal_bound P)v))
 (arg0:derives G(input P n D y A ca i))(low:derives G(Le i one))(source:derives G(work true P n D A body C cb))
 (number:derives G(raw P Natural [cb;j]))(fp:derives G(fr p))(fq:derives G(fr q))(fo:derives G(fr obs))
 (sx:sc G n x)(sb:sc G (Succ n)C)(step:derives G(edge obs n x y))
 (term_step:derives G(fire p n body x au u))(type_step:derives G(fire q n C x az z))
 (ad:adv G n C x old new)(path:prod G n U t F H price old terminal dom cod sh)
 (src:caller G root n D dom cod(pi a b)count I a b av bv)
 (go:ret G s (domcode src) av (codcode src) bv Z):derives G Z.
Proof.
 eapply (ArithmeticFusedMarkedOperandSweep.row G P N p q obs n D A body C x y ca i cb j au az u z Z v
   mp paid bs bn arg0 low source number fp fq fo sx step term_step type_step).
 exact (from_history G obs s body x old new U t F H price terminal dom cod sh root a b count I av bv one
   (ArithmeticNormalHistorySyntax.append (obs 0)y Zero x) Z fo sx sb ad path src (ArithmeticFusedMarkedOperandSweep.single_history _ _ _ _ _ step) go).
Qed.
Local Abbreviation scope_room:=ArithmeticFusedSymbolicDeclarationRead.room.
Local Abbreviation origin:=ArithmeticFusedSelectedProductFrame.functional.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation observer:=ArithmeticSelectedStampWitness.obs.

Definition covers P O:=And (Le (scope_room O)(syntax_bound P))(Le (scope_room O)(normal_bound P)).
Lemma include_source G O P (mo:derives G (conditions O))(mp:derives G (conditions P))(space:derives G(covers P O)):
 derives G (ArithmeticTypedSourceTransfer.includes O P).
Proof.
 apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mo|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro]];
 eapply transitive with (t:=scope_room O);[unfold scope_room;ArithmeticFusedZeroSelection.pick|field space|
 unfold scope_room;ArithmeticFusedZeroSelection.pick|field space].
Qed.

Definition source_scope G O P n D t B (mo:derives G (conditions O))(mp:derives G (conditions P))
 (space:derives G(covers P O))(h:derives G(ty O n D t B)):sc G n t.
Proof.
 exists (syntax_bound P),(syntax_table P);split;[exact (original_model _ _ mp)|].
 pose (inc:=include_source _ _ _ mo mp space).
 eapply (ArithmeticAuxiliaryScope.typing_scope G (normal_bound O)(syntax_bound O)(syntax_bound P)(syntax_table O)(normal_table O)(syntax_table P)n D t B);
 [field inc|exact (original_model _ _ mo)|exact (original_model _ _ mp)|exact (normal_model _ _ mo)|exact h|].
 eapply (ArithmeticScopeCarrier.head_bound _ (Add (normal_bound O)(syntax_bound O)));[| |].
 - eapply transitive with (t:=scope_room O);[unfold scope_room;ArithmeticFusedZeroSelection.pick|field space].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;t;B] 0 h)|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;t;B] 2 h)|apply ArithmeticAdditionCancellation.extend_right].
Defined.

(** The signed lambda supplies the body and both of its input grades. The
    only semantic input about the later argument is its own normal typing. *)
Theorem at_mark G X table n D fn F mark grade A body C ca i cb j g al bl height
 K P N p q obs v x y au az u z old new U t A0 H price terminal dom cod sh root a b count I av bv Z
 (s:=slot n D y A C u z ca i cb j) (O:=observer X)
 (mo:derives G(conditions O))(mk:derives G(conditions K))(mp:derives G(conditions P))
 (so:derives G(covers P O))(sk:derives G(covers P K))
 (paid:derives G(room N v))(bs:derives G(Le (syntax_bound P)v))(bn:derives G(Le (normal_bound P)v))
 (signed:derives G(origin X table n D fn F mark grade A body C ca i cb j g al bl height))
 (small:derives G(Le grade (Succ one)))(operand:derives G(typed K n D y A))
 (fp:derives G(fr p))(fq:derives G(fr q))(fo:derives G(fr obs))(sx:sc G n x)(step:derives G(edge obs n x y))
 (term_step:derives G(fire p n body x au u))(type_step:derives G(fire q n C x az z))
 (ad:adv G n C x old new)(path:prod G n U t A0 H price old terminal dom cod sh)
 (src:caller G root n D dom cod(pi a b)count I a b av bv)
 (go:ret G s (domcode src) av (codcode src) bv Z):derives G Z.
Proof.
 pose (base:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ signed))).
 pose (ranks:=and_left _ _ _ base). pose (tail:=and_right _ _ _ base).
 pose (bound:=and_left _ _ _ tail). pose (tm:=and_right _ _ _ tail).
 pose (original:=and_left _ _ _ tm). pose (normal:=and_left _ _ _ (and_right _ _ _ tm)).
 pose (ip:=include_source _ _ _ mo mp so). pose (ik:=include_source _ _ _ mk mp sk).
 pose (r:=ArithmeticRankedLookupInterfaces.copy G O P n D A C ca i cb j ip ranks).
 pose (arg0:=ArithmeticCapturedDependentApplication.typed_up G K P n D y A ik operand).
 pose (ann:=ArithmeticFusedMarkedCalleeHistory.classifier_normal _ _ _ _ _ _ _ mk mp (and_left _ _ _ sk)(and_right _ _ _ sk)(and_left _ _ _ operand)).
 pose (range0:=ArithmeticFusedMarkedCalleeHistory.classifier_normal _ _ _ _ _ _ _ mo mp (and_left _ _ _ so)(and_right _ _ _ so)original).
 assert (arg1:derives G(input P n D y A ca i)) by (apply and_intro;[exact arg0|apply and_intro;[apply and_intro;[field (and_left _ _ _ r)|exact ann]|field (and_left _ _ _ r)]]).
 assert (work0:derives G(work true P n D A body C cb)).
 { apply and_intro;[apply and_intro;[field (and_right _ _ _ r)|exact range0]|apply and_intro].
   - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ ip normal).
   - exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ ip original). }
 assert (low:derives G(Le i one)) by (apply ArithmeticDiscreteOrder.reflects;eapply transitive;[exact (and_left _ _ _ bound)|exact small]).
 exact (firing G P N p q obs v n D A body C x y ca i cb j au az u z old new U t A0 H price terminal dom cod sh root a b count I av bv Z
  mp paid bs bn arg1 low work0 (and_right _ _ _ (and_right _ _ _ r)) fp fq fo sx
  (source_scope _ _ _ _ _ _ _ mo mp so (and_left _ _ _ (and_right _ _ _ ranks))) step term_step type_step ad path src go).
Qed.
End ArithmeticFusedMarkedCallerReturn.
Print Assumptions ArithmeticFusedMarkedCallerReturn.formation.
Print Assumptions ArithmeticFusedMarkedCallerReturn.at_digit.
Print Assumptions ArithmeticFusedMarkedCallerReturn.from_history.
Print Assumptions ArithmeticFusedMarkedCallerReturn.firing.
Print Assumptions ArithmeticFusedMarkedCallerReturn.at_mark.
