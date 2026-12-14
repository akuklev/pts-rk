(** Erasing applications at the original high-grade beta and application gates.
    A body [app (var 0) r] applied to an operand [lam A (sort g)] takes a
    second greedy pass to expose [sort g]. The recorded suffix then fixes it.
    Both source classifiers and all normalized judgments come from the public
    observations. [derive] leaves the remaining high-grade cases explicit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import
  ArithmeticAdditionCancellation ArithmeticArgumentPruning ArithmeticAuxiliaryTypingConstructors
  ArithmeticBinaryConstructors ArithmeticBoundedQuantifierBlocks ArithmeticCallBounds
  ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticClauseAssignments ArithmeticClauseFormula
  ArithmeticCutCheckerTrace ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticDomainSyntax
  ArithmeticEquality ArithmeticFactTransport ArithmeticFusedCompactVariableOrigin
  ArithmeticFusedOuterSourceHigh ArithmeticFusedSpineSortResult ArithmeticFusedWorkerRow
  ArithmeticFusedZeroHead ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
  ArithmeticInductionSyntax ArithmeticLambdaClassifierComponents ArithmeticLambdaWorkerProfile
  ArithmeticLocalAssignments ArithmeticLogicalDeductions ArithmeticNaturalFunctionality
  ArithmeticNormalAtomicView ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal
  ArithmeticNormalViews ArithmeticNormalizedApplicationOrigin ArithmeticNormalizedFacts
  ArithmeticNormalizedProgram ArithmeticNumeralDeductions ArithmeticNumericConstructors
  ArithmeticOperationLeaves ArithmeticOrderDeductions ArithmeticPairDeductions
  ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryInvariantSyntax
  ArithmeticParallelHistoryMembership ArithmeticParallelHistorySortAgreement
  ArithmeticParallelPassBounds ArithmeticParallelPassEffect ArithmeticParallelPassFunctionality
  ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView ArithmeticParallelPassObservation
  ArithmeticParallelPassViewSyntax ArithmeticQuantifierBlocks ArithmeticReadbackSortGrade
  ArithmeticRigidReadback ArithmeticSelectedCodomainLeaves ArithmeticSelectedSourceHistories
  ArithmeticSelectedSubstitutionLeaves ArithmeticSelectedVariableClassifier ArithmeticShiftNodeView
  ArithmeticSortEndpointTyping ArithmeticSourceApplicationObservations
  ArithmeticSourceApplicationSelection ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaLeafCases
  ArithmeticSourceLambdaGrades ArithmeticSourceLocations ArithmeticSourceModelWitnesses
  ArithmeticSourceTypedEndpoint ArithmeticStructuralCallBounds ArithmeticSubstitutionNodeView
  ArithmeticSuperdevelopmentSubstitutionBeta ArithmeticTermTowerBounds ArithmeticTreeDeductions
  ArithmeticTypedEnvironmentSyntax ArithmeticTypedLambdaBody ArithmeticTypedSourceBetaFrame
  ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticTypedSourceLeafPackets
  ArithmeticTypedSourcePackets ArithmeticTypedSourceParallelContractum
  ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceTransfer ArithmeticTypingContext
  ArithmeticTypingLeafValues ArithmeticWitnessAssignments ArithmeticWorkerBodyParallelRoot
  EAProofTactics ElementaryArithmetic ElementaryArithmeticSyntax StructuralCodes.

Module ArithmeticFusedErasingSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn := rename_term.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation frame := ArithmeticParallelPassObservation.frame.
Local Abbreviation app := (binary TApp).
Local Abbreviation lam := (binary TLam).
Local Abbreviation srt := (unary TSort).
Local Abbreviation top := (unary TVar (nc 0)).
Local Abbreviation rr := ArithmeticParallelPassObservation.ren.
Local Abbreviation next := ArithmeticTypedSourceParallelContractum.next.

Module ErasingPass.
(** A greedy pass through a constant-sort abstraction can change its argument
    and annotation arbitrarily. Its result is still the exact written sort. *)
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation actual:=ArithmeticParallelPassObservation.actual. Local Abbreviation effect:=ArithmeticParallelPassViewSyntax.effect.
Local Abbreviation sort:=(unary TSort). 
Lemma observed_sort G q n g y(m:derives G(frame q))(h:derives G(obs q n(sort g)y)):derives G(Eq y(sort g)).
Proof. eapply or_elim;[exact h| |];apply symmetry.
 - eapply and_right;apply here.
 - eapply ArithmeticParallelPassFunctionality.sort_fixed;[apply under;exact m|apply here].
Qed.
Lemma lambda_view G q n A g head goal (m:derives G(frame q))(h:derives G(obs q n(lam A(sort g))head))
 (go:forall J f B,ext G J f->derives J(Eq(rn f head)(lam B(sort(rn f g))))->derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply(ArithmeticParallelPassNodeAgreement.open_view G q LamNode n A(sort g)head goal);
 [eapply ArithmeticParallelPassNodeView.node;[exact m|exact h]|].
 intros J f mv B t det;pose proof(mv _ m)as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm.
 pose proof(and_left _ _ _(and_right _ _ _ det))as body;rewrite ArithmeticArgumentPruning.unary_rename in body.
 pose(eq:=observed_sort _ _ _ _ _ mm body).
 apply(go J f B mv);eapply transitivity;[exact(and_right _ _ _(and_right _ _ _ det))|apply binary_equal;[apply eq_reflexivity|exact eq]].
Qed.
Lemma constant_effect G q f x y A g (m:derives G(frame q))(head:derives G(Eq f(lam A(sort g))))
 (h:derives G(effect q f x y)):derives G(Eq y(sort g)).
Proof.
 pose(e:=ArithmeticParallelPassEffect.transport _ _ _ _ _ _ _ head (eq_reflexivity _ _)h).
 pose(c:=ArithmeticTypedSourceParallelContractum.from_effect _ _ _ _ _ _ e).
 eapply ArithmeticOperationLeaves.substitution_sort_value;[exact(and_left _ _ _ m)|exact c].
Qed.
Theorem step G q n A g x y (m:derives G(frame q))(h:derives G(actual q n(ArithmeticWorkerBodyParallelRoot.root A(sort g)x)y)):
 derives G(Eq y(sort g)).
Proof.
 eapply(ArithmeticParallelPassNodeAgreement.open_view G q AppNode n(lam A(sort g))x y);
 [eapply ArithmeticParallelPassNodeView.node;[exact m|apply or_right;exact h]|].
 intros J f mv a1 x1 det;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof(mv _ m)as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm.
 pose proof(and_left _ _ _ det)as hd;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in hd.
 eapply(lambda_view J(rr f q)(rn f n)(rn f A)(rn f g)a1 _ mm hd).
 intros K k B more eq;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof(more _ mm)as model0;rewrite ArithmeticParallelPassObservation.frame_rename in model0.
 pose proof(more _ (and_right _ _ _(and_right _ _ _ det)))as eff;rewrite ArithmeticParallelPassViewSyntax.effect_rename in eff.
 exact(constant_effect _ _ _ _ _ _ _ model0 eq eff).
Qed.
End ErasingPass.

Module SelectedHead.
(** In the first physical contraction, the operator is the substituted
    operand. The argument image is obtained from the original operation. *)
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Lemma zero_from_sub G W T x r y (m:derives G(model W T(Succ W)))
 (h:derives G(fact T(Succ W)Substitute[Zero;x;app top r;y])):derives G(fact T(Succ W)Natural[nc 0;Zero]).
Proof.
 eapply ArithmeticNumericConstructors.zero;[exact m|].
 eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact h].
 unfold invoke;cbn[opcode_number tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;lia|].
 do 2 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|]);apply zero.
Qed.
Theorem open_image G W T x r y goal (m:derives G(model W T(Succ W)))
 (h:derives G(fact T(Succ W)Substitute[Zero;x;app top r;y]))
 (go:forall J f r',ext G J f->derives J(Eq(rn f y)(app(rn f x)r'))->derives J(rename_formula f goal)):derives G goal.
Proof.
 pose(z:=zero_from_sub _ _ _ _ _ _ m h).
 eapply(ArithmeticSuperdevelopmentSubstitutionBeta.open_node G AppNode W T Zero x top r y goal m h).
 intros J f more u v s point.
 pose proof(more _ m)as mm;rewrite model_rename in mm.
 pose proof(more _ z)as zz;rewrite fact_rename in zz.
 pose(leaf:=and_left _ _ _(and_right _ _ _(and_right _ _ _ point))).
 pose(id0:=ArithmeticSelectedSubstitutionLeaves.selected_cross _ _ _ _ _ _ _ _ mm mm zz leaf).
 apply(go J f v more);eapply transitivity;[exact(and_left _ _ _ point)|].
 apply binary_equal;[exact id0|apply eq_reflexivity].
Qed.
End SelectedHead.

Module History.
(** A nonempty recorded suffix beginning with a constant-sort redex ends in
    that sort, at every object-arithmetic length. *)
Import ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax.

Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root. 
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. 
Local Abbreviation pref:=ArithmeticLambdaWorkerProfile.prefix. 

Definition cfg q n L i u g:=Config(q 0)(q 5)n L i u(Pinned(srt g)).
Lemma successor G q n L i k y u A g x (m:derives G(frame q))(h:derives G(hist(q 0)(q 5)n y u i L))
 (pred:derives G(Eq i(Succ k)))(head:derives G(Eq y(root A(srt g)x))):derives G(Eq u(srt g)).
Proof.
 pose(P:=cfg q n L i u g).
 pose(d:=ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ h).
 pose(rows:=ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ h).
 assert (j:derives G(Le(Succ k)i)) by (eapply right_equality;[apply symmetry;exact pred|apply reflexive]).
 eapply(ArithmeticParallelHistoryInvariant.open_previous G P k y);[exact j|exact rows|eapply ArithmeticNormalHistoryTraversal.digit_index;[exact pred|exact d]|].
 intros J f mv z dz act;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof(mv _ head)as hd;cbn[rename_formula]in hd;rewrite ArithmeticWorkerBodyParallelRoot.root_rename,ArithmeticArgumentPruning.unary_rename in hd.
 pose proof(mv _ m)as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm.
 pose proof(mv _ h)as hh;rewrite ArithmeticNormalHistorySyntax.history_rename in hh.
 assert (at_sort:derives J(Eq z(srt(rn f g)))).
 { eapply(ErasingPass.step _ (rr f q)(rn f n)(rn f A)(rn f g)(rn f x));[exact mm|].
   eapply ArithmeticFactTransport.transport;[|exact act];split;[apply eq_reflexivity|split;[exact hd|split;[apply eq_reflexivity|exact tt]]]. }
 eapply(ArithmeticParallelHistoryInvariant.suffix J(cfg(rr f q)(rn f n)(rn f L)(rn f i)(rn f u)(rn f g))(rn f k)z).
 - exact(ArithmeticParallelHistorySortAgreement.pinned_closure J(rr f q)(rn f n)(rn f L)(rn f i)(rn f g)(rn f g)mm).
 - exact(ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ hh).
 - exact(ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ hh).
 - eapply transitive;[apply successor_right,reflexive|exact(mv _ j)].
 - exact dz.
 - exact at_sort.
Qed.
Lemma positive G i goal (p:derives G(Le(Succ Zero)i))
 (go:forall J f k,ext G J f->derives J(Eq(rn f i)(Succ k))->derives J(rename_formula f goal)):derives G goal.
Proof.
 eapply or_elim;[exact(ArithmeticNormalHistoryTraversal.split G i)| |].
 - apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
   eapply right_equality;[apply here|apply under;exact p].
 - eapply ex_elim;[apply here|].
   eapply(go _ S (Var 0));[|eapply and_right;apply here].
   intros F h;apply under;apply renaming;apply under;exact h.
Qed.
Lemma suffix G q n i y u A g x (m:derives G(frame q))(p:derives G(Le(Succ Zero)i))
 (head:derives G(Eq y(root A(srt g)x)))(h:derives G(pref(q 0)(q 5)n y u i)):derives G(Eq u(srt g)).
Proof.
 eapply ex_elim;[exact h|].
 match goal with |-derives (?H::?J) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G H);
 pose(hh:=and_right _ _ _(here J H)) end.
 eapply positive;[exact(mv _ p)|];intros K f k more pred.
 pose proof(more _ (mv _ m))as mm;rewrite !ArithmeticParallelPassObservation.frame_rename in mm.
 pose proof(more _ (mv _ head))as hd;cbn[rename_formula]in hd;rewrite !ArithmeticWorkerBodyParallelRoot.root_rename,!ArithmeticArgumentPruning.unary_rename in hd.
 pose proof(more _ hh)as hist0;rewrite ArithmeticNormalHistorySyntax.history_rename in hist0.
 cbn[shift_formula rename_formula];rewrite !ArithmeticArgumentPruning.unary_rename.
 eapply successor;[exact mm|exact hist0|exact pred|exact hd].
Qed.
End History.

Module Subject.
(** The given public history supplies both the substitution and its remaining word. *)

Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root. 

Local Abbreviation pref:=ArithmeticLambdaWorkerProfile.prefix. 

Local Ltac fields:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Theorem end_value G q n i t x L u r A g (m:derives G(frame q))(p:derives G(Le(Succ Zero)i))
 (body:derives G(Eq t(app top r)))(arg:derives G(Eq x(lam A(srt g))))(h:derives G(next q n t x L i u)):
 derives G(Eq u(srt g)).
Proof.
 eapply ex_elim;[exact h|].
 match goal with |-derives (?H::?J) _=>pose(K:=H::J);pose(mv:=ArithmeticSourceModelWitnesses.under_binder G H);
 pose(both:=and_right _ _ _(and_right _ _ _(here J H))) end.
 pose proof(mv _ body)as b;cbn[rename_formula]in b;rewrite ArithmeticBinaryConstructors.binary_rename in b.
 pose proof(mv _ m)as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm.
 assert (subrow:derives K(fact(rn S(q 1))(Succ(rn S(q 2)))Substitute[Zero;rn S x;app top(rn S r);Var 0])).
 {eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ both)];fields. }
 eapply SelectedHead.open_image;[exact(and_left _ _ _ mm)|exact subrow|].
 intros J f w more hd.
 pose proof(more _ (mv _ arg))as aa;cbn[rename_formula]in aa;rewrite !ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in aa.
 pose proof(more _ (and_right _ _ _ both))as hist;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in hist.
 pose proof(more _ mm)as mmm;rewrite ArithmeticParallelPassObservation.frame_rename in mmm.
 cbn[shift_formula rename_formula];rewrite !ArithmeticArgumentPruning.unary_rename.
 eapply History.suffix;[exact mmm|exact(more _ (mv _ p))| |exact hist].
 eapply transitivity;[exact hd|apply ArithmeticBinaryConstructors.binary_equal;[exact aa|apply eq_reflexivity]].
Qed.
End Subject.

Module SortReceipt.
(** Transport the numeral of a normal sort to the caller's genuine context. *)
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation wf:=ArithmeticFusedWorkerRow.wf.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. 
Theorem from_normal G P Q n D j g (m:derives G(conditions P))(fund:derives G(ArithmeticFusedSpineSortResult.room Q P n D g))
 (ctx:derives G(wf Q n D))(nf:derives G(norm P j(srt g))):derives G(typed Q n D(srt g)(srt(nc 0))).
Proof.
 pose(atom:=ArithmeticNormalAtomicView.normal_atomic _ TSort _ _ _ _ _ j g ltac:(discriminate)(normal_model _ _ m)nf).
 pose(sc:=ArithmeticNormalViews.leaf_scope G false _ _ _ _ _ j g(normal_model _ _ m)atom).
 eapply ex_elim;[exact(ArithmeticReadbackSortGrade.scoped G P j g(original_model _ _ m)sc)|].
 match goal with |-derives (?H::?J) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G H);pose(num:=and_right _ _ _(here J H)) end.
 pose proof(mv _ fund)as ff;rewrite ArithmeticFusedSpineSortResult.room_ren in ff.
 pose proof(mv _ ctx)as cc;unfold wf in cc;rewrite ArithmeticCheckerFacts.fact_rename in cc.
 unfold shift_formula;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticArgumentPruning.unary_rename.
 eapply ArithmeticFusedSpineSortResult.at_index;[exact ff|exact cc|exact num].
Qed.
End SortReceipt.

Module Classifier.
(** The canonical result classifier of the application to de Bruijn zero.
    All observations occur in the single normalized source model. *)
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors EAProofTactics.ProjectGet.

Local Abbreviation ty := ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf := ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation raw P := (fact(syntax_table P)(Succ(syntax_bound P))).
Local Abbreviation pi:=(binary TPi). 
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation sort:=(unary TSort). Local Abbreviation base:=(sort(nc 0)).

Local Ltac agree:=repeat first[split|assumption|apply eq_reflexivity|exact tt].
Theorem operand G P n D Ann sg A (m:derives G(conditions P))
 (typed:derives G(ty P n D(lam Ann(sort sg))A))(normal0:derives G(nf P n(lam Ann(sort sg)))):
 derives G(Eq A(pi Ann base)).
Proof.
 eapply (ArithmeticLambdaClassifierComponents.choose G P n D Ann(sort sg)A _ m normal0 typed).
 intros J f C move shape;cbn [rename_formula];rewrite binary_rename.
 pose proof(move _ m)as mm;rewrite conditions_rename in mm.
 pose proof(move _ typed)as tp;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,binary_rename,ArithmeticArgumentPruning.unary_rename in tp.
 pose proof(move _ (ArithmeticFusedZeroHead.first G P LamNode n Ann(sort sg)m normal0))as na;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in na.
 set(Q:=rename_parameters f P)in *.
 assert(t:derives J(ty Q(rn f n)(rn f D)(lam(rn f Ann)(sort(rn f sg)))(pi(rn f Ann)C))).
 { eapply ArithmeticFactTransport.transport;[|exact tp];agree. }
 pose(body:=and_right _ _ _ (ArithmeticTypedLambdaBody.body _ _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mm) na t)).
 pose(cod:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mm) body).
 eapply transitivity;[exact shape|apply binary_equal;[apply eq_reflexivity|apply symmetry;exact cod]].
Qed.
Lemma shifted_fiber G W R k Ann U B (m:derives G(model W R(Succ W)))
 (s:derives G(fact R(Succ W)Shift[k;pi Ann base;pi U B])):derives G(Eq B base).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticShiftNodeView.node_view G PiNode W R k Ann base(pi U B)m s)].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula].
 match goal with |-derives (?H::?C) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_block 2 G W H);
 pose proof(and_left _ _ _ (here C H))as eq;pose(right:=and_right _ _ _ (and_right _ _ _ (here C H)))end.
 unfold ArithmeticClauseFormula.up in eq;rewrite binary_rename in eq.
 pose proof(mv _ m)as mm;rewrite model_rename in mm.
 eapply transitivity;[exact(binary_second _ TPi _ _ _ _ eq)|eapply ArithmeticOperationLeaves.shift_sort_value;[exact mm|exact right]].
Qed.
Theorem application G P n D A Ann arg C (m:derives G(conditions P))
 (decl:derives G(Eq A(pi Ann base)))
 (typed:derives G(ty P(Succ n)(xt D A)(app top arg)C))
 (normal0:derives G(nf P(Succ n)(app top arg))):derives G(Eq C base).
Proof.
 pose(narg:=ArithmeticFusedZeroHead.second G P AppNode(Succ n)top arg m normal0).
 eapply(ArithmeticNormalizedApplicationOrigin.observe _ _ _ _ _ _ _ _ m typed narg).
 intros J f U B ca av cb bv t h b move parts.
 cbn [rename_formula];pose proof(move _ m)as mm;rewrite conditions_rename in mm.
 pose proof(move _ decl)as d;cbn [rename_formula] in d;rewrite binary_rename in d.
 set(Q:=rename_parameters f P) in *.
 pose proof(and_left _ _ _ parts)as op;rewrite binary_rename in op.
 pose(shift0:=ArithmeticSelectedVariableClassifier.variable_shift J Q(rn f n)(rn f D)(rn f A)(nc 0)(pi U B) mm
 (ArithmeticTypedSourceLeafPackets.zero_value J Q mm) op).
 assert(sh:derives J(raw Q Shift[Zero;pi(rn f Ann)base;pi U B])) by (eapply ArithmeticFactTransport.transport;[|exact shift0];agree).
 pose(fiber:=shifted_fiber J _ _ _ _ _ _ (original_model _ _ mm)sh).
 assert(sub:derives J(raw Q Substitute[Zero;rn f arg;base;t])) by (eapply ArithmeticFactTransport.transport;[|get parts];agree).
 pose(exact_sort:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ mm) sub).
 assert(output_read:derives J(ArithmeticTypedSourcePackets.read Q(Succ(rn f n))t h(rn f C))) by (get parts).
 assert(rd:derives J(ArithmeticTypedSourcePackets.read Q(Succ(rn f n))base h(rn f C))) by (eapply ArithmeticFactTransport.transport;[|exact output_read];agree).
 apply symmetry;exact(ArithmeticRigidReadback.leaf J false _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)rd).
Qed.
Theorem fixed G P n D A t B x right Ann sg (m:derives G(conditions P))
 (tx:derives G(ty P n D x A))(nx:derives G(nf P n x))
 (tb:derives G(ty P(Succ n)(xt D A)t B))(nb:derives G(nf P(Succ n)t))
 (subject:derives G(Eq t(app top right)))(argument:derives G(Eq x(lam Ann(sort sg)))):
 derives G(Eq B base).
Proof.
 eapply(application G P n D A Ann right B);[exact m|eapply(operand G P n D Ann sg A);[exact m| |]| |].
 - eapply ArithmeticFactTransport.transport;[|exact tx];agree.
 - eapply ArithmeticFactTransport.transport;[|exact nx];agree.
 - eapply ArithmeticFactTransport.transport;[|exact tb];agree.
 - eapply ArithmeticFactTransport.transport;[|exact nb];agree.
Qed.
End Classifier.

Module Endpoint.
(** Reinstall both output judgments in the same normalized table and context
    as the public caller. The numeral of the returned universe comes from the
    physical lambda operand, including for a nonstandard input grade. *)
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
  ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectGet.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation s0:=(srt(nc 0)).
Local Abbreviation exd:=(binary GExtend).

Local Abbreviation resources:=ArithmeticSourceApplicationObservations.resources. Local Abbreviation result:=ArithmeticSourceTypedEndpoint.typed.
Local Ltac fields:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Lemma returned G P Q v q n D A t x L i u right Ann sg
 (res:derives G(resources P Q v))(m:derives G(frame q))(pos:derives G(Le(Succ Zero)i))
 (arg:derives G(ty P n D x A))(nx:derives G(norm P n x))
 (body:derives G(Eq t(app top right)))(operand:derives G(Eq x(lam Ann(srt sg))))(sub:derives G(next q n t x L i u)):
 derives G(ArithmeticFusedCompactVariableOrigin.typed Q n D u s0).
Proof.
 assert(mp:derives G(conditions P))by(get res). assert(mq:derives G(conditions Q))by(get res).
 assert(inc:derives G(ArithmeticTypedSourceTransfer.includes P Q))by(get res).
 assert(paid:derives G(Le(normal_bound P)v))by(get res).
 pose(ctx0:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mp)arg).
 pose(ctx:=ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Wf _ inc ctx0).
 pose(bounds:=fun j=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing[n;D;x;A]j arg)paid).
 assert(sort_nf:derives G(norm P n(lam Ann(srt sg))))by(eapply ArithmeticFactTransport.transport;[|exact nx];fields).
 pose(child:=and_right _ _ _(ArithmeticNormalViews.node_children G ArithmeticBinaryConstructors.LamNode _ _ _ _ _ n Ann(srt sg)(normal_model _ _ mp)sort_nf)).
 assert(cap:derives G(Le sg v)).
 {eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|].
  eapply transitive;[exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Normal[Succ n;srt sg]1 child)|exact paid]. }
 assert(fund:forall c,derives G(Le c v)->derives G(ArithmeticFusedSpineSortResult.room Q P n D c)).
 {intros c fee;eapply ArithmeticSortEndpointTyping.funding;[exact mq|exact mp| | |exact(bounds 0)|exact(bounds 1)|exact fee].
  all:eapply transitive;[apply(height_monotone 256 384);lia|get res]. }
 pose(val:=SortReceipt.from_normal _ _ _ _ _ _ _ mp(fund sg cap)ctx child).
 pose(eu:=Subject.end_value _ _ _ _ _ _ _ _ _ _ _ m pos body operand sub).
 pose(ue:=symmetry _ _ _ eu).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ val)| |exact(and_right _ _ _ val)];fields.
Qed.
Theorem typed G P Q v q n D A C t x g L K i u z right Ann sg
 (res:derives G(resources P Q v))(m:derives G(frame q))(pos:derives G(Le(Succ Zero)i))
 (arg:derives G(ty P n D x A))(nx:derives G(norm P n x))(family:derives G(ty P(Succ n)(exd D A)C(srt g)))
 (body:derives G(Eq t(app top right)))(operand:derives G(Eq x(lam Ann(srt sg))))(cls:derives G(Eq C s0))
 (sub:derives G(next q n t x L i u))(cod:derives G(next q n C x K i z)):derives G(result Q n D u z g).
Proof.
 pose(val:=returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ res m pos arg nx body operand sub).
 pose(cost:=height_monotone 256 384 ltac:(lia) G v).
 assert (bs:derives G(Le(iterate 256 v)(syntax_bound Q)))by(eapply transitive;[exact cost|get res]).
 assert (bn:derives G(Le(iterate 256 v)(normal_bound Q)))by(eapply transitive;[exact cost|get res]).
 pose(base:=ArithmeticSelectedCodomainLeaves.sort_value G P Q q v n D A C x g(nc 0)K i z
  ltac:(get res)ltac:(get res)ltac:(get res)m ltac:(get res)bs bn family arg cls cod).
 pose(ze:=symmetry _ _ _(and_left _ _ _ base)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ val)];fields|].
 apply and_intro;[exact(and_right _ _ _ val)|exact(and_right _ _ _ base)].
Qed.
End Endpoint.

Module Public.
(** The actual beta and lambda-application source observations discharge the
    model, funding, typing and both history inputs of the erasing calculation. *)
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
  ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
  EAProofTactics.ProjectGet.

Local Abbreviation exd:=(binary GExtend). 
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation result:=ArithmeticSourceTypedEndpoint.typed.
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z right Ann sg
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z)
 (pos:derives G(Le(Succ Zero)(p 12)))(body:derives G(Eq(wt 7)(app top right)))
 (arg:derives G(Eq(wx 7)(lam Ann(srt sg)))):
 derives G(result(at_model b)(p 2)(p 3)u z(p 13)).
Proof.
 destruct(ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs) as [mp mq inc sw nw bs bn nn dd].
 destruct obs as [[tr o bg rr da dc dt dx] grd index0 fr sub cod].
 pose(P:=at_model w).
 pose(ia:=ArithmeticTypedSourceBetaFrame.at_sort G P(p 2)(p 3)(p 5)(p 11)wa mp da).
 pose(ic:=ArithmeticTypedSourceBetaFrame.at_sort G P(Succ(p 2))(exd(p 3)(wa 7))(p 7)(p 13)wc mp dc).
 pose(it0:=ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mp dt ic).
 pose(ix:=ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mp dx ia).
 eapply(Endpoint.typed G P(at_model b)v(share v q)(p 2)(p 3)(wa 7)(wc 7)(wt 7)(wx 7)(p 13)j h(p 12)u z right Ann sg).
 - apply and_intro;[exact mp|apply and_intro;[exact mq|apply and_intro;[exact inc|apply and_intro;[exact nw|apply and_intro]]]].
   all:eapply transitive;[apply(height_monotone 384 1100);lia|assumption].
 - exact(ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr).
 - exact pos.
 - eapply ArithmeticTypedSourceImages.typed;exact ix.
 - eapply ArithmeticTypedSourceImages.normal_value;exact ix.
 - eapply ArithmeticTypedSourceImages.typed;exact ic.
 - exact body.
 - exact arg.
 - eapply Classifier.fixed;[exact mp|eapply ArithmeticTypedSourceImages.typed;exact ix|eapply ArithmeticTypedSourceImages.normal_value;exact ix|
   eapply ArithmeticTypedSourceImages.typed;exact it0|eapply ArithmeticTypedSourceImages.normal_value;exact it0|exact body|exact arg].
 - exact(and_right _ _ _ sub).
 - exact(and_right _ _ _ cod).
Qed.
Theorem application G b e mid stop r d h C p w s v q L K u z right Ann sg
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s None v q L K u z)
 (pos:derives G(Le(Succ Zero)(w 15)))(body:derives G(Eq(w 1)(app top right)))
 (arg:derives G(Eq(w 2)(lam Ann(srt sg)))):
 derives G(ArithmeticSourceApplicationSelection.target None(at_model stop)p w u z).
Proof.
 pose(paid:=ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 pose(mp:=and_left _ _ _ paid).
 destruct obs as [base children digit fr sub cod].
 pose(test:=ArithmeticSourceApplicationObservations.source_type G(at_model mid)p w None mp children).
 pose(parts:=ArithmeticTypedSourceParallelEntries.selected G(at_model mid)p w None mp children).
 pose(vals:=and_left _ _ _ children).
 pose(ranks:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ vals)))).
 pose(x:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ vals)))).
 eapply(Endpoint.typed G(at_model mid)(at_model stop)v(share v q)(p 0)(p 1)(w 10)(w 11)(w 1)(w 2)(w 16)L K(w 15)u z right Ann sg);
 [exact paid|exact(ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr)|exact pos|eapply ArithmeticTypedSourceImages.typed;exact x|get parts|get ranks|exact body|exact arg|eapply Classifier.fixed;[exact mp|eapply ArithmeticTypedSourceImages.typed;exact x|get parts|exact test|get parts|exact body|exact arg]|exact(and_right _ _ _ sub)|exact(and_right _ _ _ cod)].
Qed.
(** The neutral-operator caller tests its substituted family. In this mode the
    endpoint only needs formation, and its requested universe is explicit. *)
Theorem neutral G b e mid stop r d h C p w s kind v q L K u z right Ann sg
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s(Some kind)v q L K u z)
 (pos:derives G(Le(Succ Zero)(w 15)))(body:derives G(Eq(w 11)(app top right)))
 (arg:derives G(Eq(w 2)(lam Ann(srt sg)))):
 derives G(ArithmeticSourceApplicationSelection.target(Some kind)(at_model stop)p w u z).
Proof.
 pose(paid:=ArithmeticSourceApplicationObservations.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs).
 destruct obs as [base children digit fr sub cod].
 pose(parts:=ArithmeticTypedSourceParallelEntries.selected G(at_model mid)p w(Some kind)(and_left _ _ _ paid)children).
 pose(vals:=and_left _ _ _ children).
 pose(x:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ vals)))).
 pose(test:=ArithmeticSourceApplicationObservations.source_type G(at_model mid)p w(Some kind)(and_left _ _ _ paid)children).
 pose(cls:=Classifier.fixed G(at_model mid)(p 0)(p 1)(w 10)(w 11)(srt(w 16))(w 2)right Ann sg (and_left _ _ _ paid)
  (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ x)ltac:(get parts)test ltac:(get parts)body arg).
 pose(done0:=Endpoint.returned G(at_model mid)(at_model stop)v(share v q)(p 0)(p 1)(w 10)(w 11)(w 2)K(w 15)z right Ann sg
  paid(ArithmeticTypedSourceParallelContractum.shared_model _ _ _ fr)pos (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ x)
  ltac:(get parts) body arg(and_right _ _ _ cod)).
 apply and_intro;[|exact(and_right _ _ _ done0)].
 eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ done0)].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact cls|exact tt]]]].
Qed.
End Public.

Module Cases.
(** A bounded source predicate packages the two shapes. Both words and every
    result value still come from the original public observations. *)
Import ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticSourceLocations.ArithmeticSourceLocations.

Definition pattern t x:=exists_block 3 (Add t x)
 (And(Eq(up 3 t)(app top(Var 2)))(Eq(up 3 x)(lam(Var 1)(srt(Var 0))))).
Lemma pattern_bounded t x:bounded(pattern t x).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;repeat constructor. Qed.
Lemma introduce G t x right A g (subject:derives G(Eq t(app top right)))(operand:derives G(Eq x(lam A(srt g)))):
 derives G(pattern t x).
Proof.
 pose(input_room:=ArithmeticAdditionCancellation.extend_right G t x).
 pose(arg_room:=ArithmeticDigitBounds.extend_left G t x).
 assert (r:derives G(Le right t))by(eapply right_equality;[apply symmetry;exact subject|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound]).
 assert (a:derives G(Le A x))by(eapply right_equality;[apply symmetry;exact operand|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]).
 assert (sg:derives G(Le g x))by(eapply right_equality;[apply symmetry;exact operand|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound]]).
 unfold pattern;eapply(ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>match i with 0=>g|1=>A|_=>right end)).
 - intros [|[|[|i]]] hi;try lia;eapply transitive;[exact sg|exact arg_room|exact a|exact arg_room|exact r|exact input_room].
 - cbn[subst_formula subst_term];rewrite !ArithmeticLocalAssignments.assign_up.
   apply and_intro;assumption.
Qed.
Definition when_high G t x i Z (go:forall J f right A g,ext G J f->
 derives J(Le(Succ Zero)(rn f i))->derives J(Eq(rn f t)(app top right))->derives J(Eq(rn f x)(lam A(srt g)))->derives J(rename_formula f Z)):
 derives G(Imp(pattern t x)(Imp(Le(Succ(Succ Zero))i)Z)).
Proof.
 apply imp_intro,imp_intro;eapply(eliminate 3 (Add t x));[|apply under,here];unfold raise.
 match goal with |-derives (?F::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 3 (Le(Succ(Succ Zero))i::pattern t x::G) (Add t x) F);
 pose(point:=here J F)end.
 eapply(go _ (fun j=>3+j)(Var 2)(Var 1)(Var 0)).
 - intros H d;apply m,under,under;exact d.
 - eapply transitive;[apply successor_right,reflexive|exact(m _ (here _ _))].
 - exact(and_left _ _ _ point).
 - exact(and_right _ _ _ point).
Qed.
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z
 (obs:ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z):
 derives G(Imp(pattern(wt 7)(wx 7))(Imp(Le(Succ(Succ Zero))(p 12))(ArithmeticSourceTypedEndpoint.typed(at_model b)(p 2)(p 3)u z(p 13)))).
Proof.
 apply when_high;intros J f right A g mv pos body operand.
 rewrite ArithmeticSourceTypedEndpoint.typed_ren,ArithmeticSourceLocations.at_model_rename.
 exact(Public.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ right A g
 (ArithmeticSourceBetaLeafCases.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv obs)pos body operand).
Qed.
Theorem application G b e mid stop r d h C p w s mode v q L K u z
 (obs:ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q L K u z):
 derives G(Imp(pattern(ArithmeticTypedSourceParallelEntries.subject mode w)(w 2))
 (Imp(Le(Succ(Succ Zero))(w 15))(ArithmeticSourceApplicationSelection.target mode(at_model stop)p w u z))).
Proof.
 apply when_high;intros J f right A g mv pos body operand.
 rewrite ArithmeticSourceApplicationObservations.target_ren,ArithmeticSourceLocations.at_model_rename.
 pose(o:=ArithmeticSourceApplicationObservations.lift G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mv obs).
 destruct mode as [kind|];[eapply Public.neutral|eapply Public.application];[exact o|exact pos|exact body|exact operand|exact o|exact pos|exact body|exact operand].
Qed.
End Cases.

(** Remove the selected erasing family from both remaining high-grade
    obligations while retaining the previously discharged source-tree cases. *)
Import ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation two:=(Succ(Succ Zero)). Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Local Abbreviation trees:=ArithmeticFusedOuterSourceHigh.beyond_source_trees. Local Abbreviation evidence:=ArithmeticSourceLambdaGrades.evidence.
Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject. Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation target:=ArithmeticSourceApplicationSelection.target. Local Abbreviation pattern:=Cases.pattern.
Definition remaining Q t C x Z:=trees Q t C (Imp(Not(pattern t x))Z).
Definition beta_remaining:=forall G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body,
 ArithmeticSourceBetaLeafCases.observations G e a b c r d i k w p wa wc wt wx v q j h u z->
 derives G(Eq(wt 7)(binary(tag shape)left right))->derives G(Eq(wx 7)(binary TLam A body))->
 evidence G(at_model w)(p 2)(p 3)(wa 7)(p 11)(p 12)A body
 (remaining(at_model w)(wt 7)(wc 7)(wx 7)(Imp(Le two(p 12))(typed(at_model b)(p 2)(p 3)u z(p 13)))).
Definition application_remaining:=forall G b e mid stop r d h C p w s mode v q j k u z shape left right A body,
 ArithmeticSourceApplicationObservations.observations G b e mid stop r d h C p w s mode v q j k u z->
 derives G(Eq(sub mode w)(binary(tag shape)left right))->derives G(Eq(w 2)(binary TLam A body))->
 evidence G(at_model mid)(p 0)(p 1)(w 10)(w 14)(w 15)A body
 (remaining(at_model mid)(sub mode w)(w 11)(w 2)(Imp(Le two(w 15))(target mode(at_model stop)p w u z))).
Lemma discharge G A B P Z (yes:derives G(Imp P Z))(rest:derives G(Imp A(Imp B(Imp(Not P)Z)))):derives G(Imp A(Imp B Z)).
Proof.
 apply imp_intro,imp_intro;eapply or_elim;[exact(classical _ P)| |].
 - eapply imp_elim;[do 3 apply under;exact yes|apply here].
 - eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[do 3 apply under;exact rest|apply under,under,here]|apply under,here]|apply here].
Qed.
Theorem beta(rest:beta_remaining):ArithmeticFusedOuterSourceHigh.beta_gate_for trees.
Proof.
 intros G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body obs node lam
 J f X S1 C aa lo bb hi U V l h1 r1 z1 mv obsX ready frame et mx origin.
 eapply discharge;[exact(mv _ (Cases.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs))|
 exact(rest G e a b c r d i k w p wa wc wt wx v q j h u z shape left right A body obs node lam
 J f X S1 C aa lo bb hi U V l h1 r1 z1 mv obsX ready frame et mx origin)].
Qed.
Theorem application(rest:application_remaining):ArithmeticFusedOuterSourceHigh.application_gate_for trees.
Proof.
 intros G b e mid stop r d h C p w s mode v q j k u z shape left right A body obs node lam
 J f X S1 C1 aa lo bb hi U V l h1 r1 z1 mv obsX ready frame et mx origin.
 eapply discharge;[exact(mv _ (Cases.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ obs))|
 exact(rest G b e mid stop r d h C p w s mode v q j k u z shape left right A body obs node lam
 J f X S1 C1 aa lo bb hi U V l h1 r1 z1 mv obsX ready frame et mx origin)].
Qed.
Theorem derive (a:application_remaining)(b:beta_remaining):derives [] ArithmeticCutCheckerTrace.consistency.
Proof. exact(ArithmeticFusedOuterSourceHigh.derive_beyond_source_trees(application a)(beta b)). Qed.

End ArithmeticFusedErasingSource.
Print Assumptions ArithmeticFusedErasingSource.Public.beta.
Print Assumptions ArithmeticFusedErasingSource.Public.application.
Print Assumptions ArithmeticFusedErasingSource.Public.neutral.
Print Assumptions ArithmeticFusedErasingSource.Cases.introduce.
Print Assumptions ArithmeticFusedErasingSource.derive.
