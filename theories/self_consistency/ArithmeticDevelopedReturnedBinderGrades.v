(** A signed source judgment and its product formation determine the
    prices requested by an enclosing caller, in any physical observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction
 ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformLambdaView ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyTransport ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRootedDeadline
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkTable ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticRankedLookupInterfaces
 ArithmeticDevelopedSelectedBody ArithmeticDevelopedReturnedBinderOrigin ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedPathDeclarationNestedReturn
 ArithmeticHereditaryNormalSetup ArithmeticOffsetSubstitutionSetup ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticLiftedPassEdges ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticDomainSyntax.
Module ArithmeticDevelopedReturnedBinderGrades.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at. Local Abbreviation node:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation row:=ArithmeticRankedRedexCases.entry. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation read_ren:=ArithmeticFusedPathDeclarationNestedReturn.read_ren. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align. Local Abbreviation post:=ArithmeticUniformSweepBeta.post. Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker. Local Abbreviation shape:=(ArithmeticFusedOccurrenceCopyHead.shape true).
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation orig:=ArithmeticDevelopedReturnedBinderOrigin.origins.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Definition declaration X Z n D t l U V a I b J:=And(node X Z n D t(pi U V)l)(grades(obs X)n D U V a I b J).
Lemma declaration_ren X Z n D t l U V a I b J f:rename_formula f(declaration X Z n D t l U V a I b J)=
 declaration(rx f X)(rn f Z)(rn f n)(rn f D)(rn f t)(rn f l)(rn f U)(rn f V)(rn f a)(rn f I)(rn f b)(rn f J).
Proof. unfold declaration;cbn[rename_formula];rewrite ArithmeticFusedSelectedTypedMark.row_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticRankedLookupInterfaces.grades_ren;reflexivity. Qed.

Theorem compare G X Z n D t l U V a I b J q m i j (mc:derives G(conditions(obs X)))(table:derives G(chart X Z))(source:derives G(rank(src X)))
 (typed:derives G(declaration X Z n D t l U V a I b J))(physical:derives G(rank q))(seen:derives G(read0 q m t l i j)):
 derives G(And(Eq I i)(Eq J j)).
Proof.
 eapply(ArithmeticDevelopedSelectedBody.from_observer G q m X Z n D t(pi U V)l i j _ table source(and_left _ _ _ typed)physical seen).
 intros K f v more fit body;pose(Y:=rx f X).
 pose proof(more _ typed)as original;rewrite declaration_ren in original.
 pose proof(and_left _ _ _ body)as term0.
 assert(literal:derives K(node Y(rn f Z)(rn f n)(rn f D)(lam(v 0)(v 1))(pi(rn f U)(rn f V))(rn f l))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ original)];eqs. }
 pose(rd:=ArithmeticFusedPathDeclarationNestedLambda.reading K Y(rn f Z)(rn f n)(rn f D)(v 0)(v 1)(rn f U)(rn f V)(rn f a)(rn f I)(rn f b)(rn f J)(rn f l)
 ltac:(lift more mc conditions_rename)ltac:(lift more table ArithmeticFusedSelectedTypedMarkTable.model_ren)literal(and_right _ _ _ original)).
 pose(expected:=ArithmeticFusedOccurrenceCopyInterfaceUse.point K(src Y)(rn f n)(lam(v 0)(v 1))(rn f l)(rn f t)(rn f l)(rn f I)(rn f J)term0(eq_reflexivity _ _)rd).
 eapply(ArithmeticDevelopedSelectedBody.prices K(src Y)(rn f n)(rn f t)(rn f l)(v 0)(v 1)(v 6)(rn f i)(v 7)(v 8)(rn f j)(v 11)(rn f I)(rn f J)
 (ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more source)expected term0);field body.
Qed.

Definition calibrated G p n t l I J:=forall K f i j,mv G K f->derives K(read0(pars(rr f p))(rn f n)(rn f t)(rn f l)i j)->
 derives K(And(Eq(rn f I)i)(Eq(rn f J)j)).
Theorem from_source G X Z n D t l U V a I b J p m (mc:derives G(conditions(obs X)))(table:derives G(chart X Z))(source:derives G(rank(src X)))
 (typed:derives G(declaration X Z n D t l U V a I b J))(physical:derives G(ArithmeticUniformStampObservers.models p)):calibrated G p m t l I J.
Proof.
 intros K f i j ext read.
 eapply(compare K(rx f X)(rn f Z)(rn f n)(rn f D)(rn f t)(rn f l)(rn f U)(rn f V)(rn f a)(rn f I)(rn f b)(rn f J)(pars(rr f p))(rn f m)i j).
 - lift ext mc conditions_rename.
 - lift ext table ArithmeticFusedSelectedTypedMarkTable.model_ren.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ ext source).
 - lift ext typed declaration_ren.
 - pose proof(ext _ physical)as bank;rewrite ArithmeticUniformStampObservers.models_ren in bank;field bank.
 - exact read.
Qed.

Lemma not_lambda G p n t l I J (no:derives G(Not(shape t))):calibrated G p n t l I J.
Proof.
 intros K f i j more seen;apply false_elim;eapply imp_elim;[|exact(ArithmeticDevelopedSelectedBody.shape_of_read K(pars(rr f p))(rn f n)(rn f t)(rn f l)i j seen)].
 pose proof(more _ no)as neg;unfold Not in neg;cbn[rename_formula]in neg;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in neg;exact neg.
Qed.
Lemma source_prices G p (s r:nat->term) I J (body:calibrated G p(Succ(s 1))(r 3)(r 11)I J)
 (arg:calibrated G p(s 1)(r 6)(r 7)I J) K f out i j (more:mv G K f)(origins:derives K(orig(rr f p)(rr f s)(rr f r)out i j)):
 derives K(And(Eq(rn f I)i)(Eq(rn f J)j)).
Proof.
 eapply or_elim;[exact origins| |].
 - eapply(body _ f i j);[intros B h;apply under,more;exact h|apply here].
 - eapply(arg _ f i j);[intros B h;apply under,more;exact h|do 2 eapply and_right;apply here].
Qed.

Theorem realize G p s r d old P C out h B u I J (fr:frame G p old s d r P)(aligned:derives G(align s r))
 (copied:derives G(cert(worker p s r d)C out h))(last:derives G(post p s r d out h))(raw:derives G(Eq(r 9)(lam B u)))
 (body:calibrated G p(Succ(s 1))(r 3)(r 11)I J)(arg:calibrated G p(s 1)(r 6)(r 7)I J):
 derives G(read0(pars p)(s 1)(r 9)out I J).
Proof.
 pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 eapply(ArithmeticFusedOccurrenceCopyTransport.destination G p d(s 1)(r 9)out(s 10)h B u _ bank(and_left _ _ _ last)raw).
 intros K f i j more seen;rewrite read_ren.
 assert(cp:derives K(cert(worker(rr f p)(rr f s)(rr f r)(rn f d))(rn f C)(rn f out)(rn f h))).
 { pose proof(more _ copied)as q;rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren,
    (ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren p s r d f))in q;exact q. }
 pose(back:=ArithmeticDevelopedReturnedBinderOrigin.at_firing K(rr f p)(rr f s)(rr f r)(rn f d)old(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(rn f C)(rn f out)(rn f h)i j
 (ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ more fr)(more _ aligned)cp ltac:(lift more last ArithmeticUniformSweepBeta.post_ren)seen).
 pose(paid:=source_prices G p s r I J body arg K f(rn f out)i j more back).
 eapply ArithmeticDevelopedReturnedBinderOrigin.regrade;[exact seen|apply symmetry;exact(and_left _ _ _ paid)|apply symmetry;exact(and_right _ _ _ paid)].
Qed.

Theorem retained G X Z n D U V a I b J p s r d old P C out h B u
 (mc:derives G(conditions(obs X)))(table:derives G(chart X Z))(source:derives G(rank(src X)))
 (typed:derives G(declaration X Z n D(r 3)(r 11)U V a I b J))(arg:derives G(Not(shape(r 6))))
 (fr:frame G p old s d r P)(aligned:derives G(align s r))(copied:derives G(cert(worker p s r d)C out h))
 (last:derives G(post p s r d out h))(raw:derives G(Eq(r 9)(lam B u))):derives G(read0(pars p)(s 1)(r 9)out I J).
Proof.
 exact(realize G p s r d old P C out h B u I J fr aligned copied last raw
 (from_source G X Z n D(r 3)(r 11)U V a I b J p(Succ(s 1))mc table source typed(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr))
 (not_lambda G p(s 1)(r 6)(r 7)I J arg)).
Qed.

(** A literal binder in the old body survives even if the swept operand
    is itself a lambda. Only that body's signed prices are then needed. *)
Theorem from_binder G p s r d old P C out h A t B u I J (fr:frame G p old s d r P)(aligned:derives G(align s r))
 (copied:derives G(cert(worker p s r d)C out h))(last:derives G(post p s r d out h))(pre:derives G(Eq(r 3)(lam A t)))
 (raw:derives G(Eq(r 9)(lam B u)))(body:calibrated G p(Succ(s 1))(r 3)(r 11)I J):derives G(read0(pars p)(s 1)(r 9)out I J).
Proof.
 pose(bank:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr).
 pose(root:=and_left _ _ _ last).
 pose(rt:=ArithmeticUniformLambdaView.move _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity G _)(eq_reflexivity G _)raw root).
 eapply(ArithmeticUniformLambdaView.observe G p d(s 1)B u out(s 10)h _ bank rt).
 intros K f al bl ag bg dom ah bh more seen;rewrite read_ren.
 assert(cp:derives K(cert(worker(rr f p)(rr f s)(rr f r)(rn f d))(rn f C)(rn f out)(rn f h))).
 { pose proof(more _ copied)as c;rewrite ArithmeticFusedOccurrenceCopyRootedDeadline.certified_ren,
    (ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren p s r d f))in c;exact c. }
 pose proof(more _ raw)as final;cbn[rename_formula]in final;rewrite ArithmeticBinaryConstructors.binary_rename in final.
 pose proof(more _ pre)as start;cbn[rename_formula]in start;rewrite ArithmeticBinaryConstructors.binary_rename in start.
 pose(previous:=ArithmeticDevelopedReturnedBinderOrigin.retained K(rr f p)(rr f s)(rr f r)(rn f d)old(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)
 (rn f C)(rn f out)(rn f h)(rn f A)(rn f t)(rn f B)(rn f u)al bl ag bg dom ah bh
 (ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ more fr)(more _ aligned)cp start final seen).
 pose(eq0:=body K f dom bg more previous).
 eapply(ArithmeticDevelopedReturnedBinderOrigin.at_view K(rr f p)(rn f d)(rn f(s 1))(rn f(r 9))(rn f out)(rn f(s 10))(rn f h)(rn f B)(rn f u)
 al bl ag bg dom ah bh(rn f I)(rn f J)final ltac:(lift more root ArithmeticUniformStampObservers.row_ren)seen).
 apply and_intro;apply symmetry;[exact(and_left _ _ _ eq0)|exact(and_right _ _ _ eq0)].
Qed.

Theorem from_operand G X Z n D U V a I b J p s r d old P C out h B u
 (mc:derives G(conditions(obs X)))(table:derives G(chart X Z))(source:derives G(rank(src X)))
 (typed:derives G(declaration X Z n D(r 6)(r 7)U V a I b J))(body:derives G(Not(shape(r 3))))
 (fr:frame G p old s d r P)(aligned:derives G(align s r))(copied:derives G(cert(worker p s r d)C out h))
 (last:derives G(post p s r d out h))(raw:derives G(Eq(r 9)(lam B u))):derives G(read0(pars p)(s 1)(r 9)out I J).
Proof.
 exact(realize G p s r d old P C out h B u I J fr aligned copied last raw (not_lambda G p(Succ(s 1))(r 3)(r 11)I J body)
 (from_source G X Z n D(r 6)(r 7)U V a I b J p(s 1)mc table source typed(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ fr))).
Qed.
End ArithmeticDevelopedReturnedBinderGrades.
Print Assumptions ArithmeticDevelopedReturnedBinderGrades.from_source.
Print Assumptions ArithmeticDevelopedReturnedBinderGrades.realize.
Print Assumptions ArithmeticDevelopedReturnedBinderGrades.retained.
Print Assumptions ArithmeticDevelopedReturnedBinderGrades.from_binder.
Print Assumptions ArithmeticDevelopedReturnedBinderGrades.from_operand.
