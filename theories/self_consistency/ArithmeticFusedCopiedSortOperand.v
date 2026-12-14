(** A sort or a product of sorts used as the argument of a copied
    zero-headed application. Its original typing identifies the shifted
    callee annotation independently of the classifier history. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticNormalizedProgram ArithmeticTypedSourceTransfer ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedCompactVariableOrigin ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction
 ArithmeticFusedCopiedOperandTyping ArithmeticTypingLeafValues ArithmeticSelectedCodomainLeaves ArithmeticTypingContext ArithmeticAuxiliaryTypingConstructors
 ArithmeticTermTowerBounds ArithmeticSortEndpointTyping ArithmeticSourceBetaSort ArithmeticFusedSourceLiteralProduct ArithmeticTypedSourceLeafPackets
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticFusedZeroHead ArithmeticBetaProductTyping ArithmeticSourceModelWitnesses.
Module ArithmeticFusedCopiedSortOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar).
Local Abbreviation srt:=(unary TSort). Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation raw P op xs:=(fact(syntax_table P)(Succ(syntax_bound P))op xs). Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Opaque iterate.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Lemma annotation G P A S c (mp:derives G(conditions P))(sh:derives G(raw P Shift[Zero;A;S]))(eq0:derives G(Eq S(srt c))):derives G(Eq S A).
Proof.
 assert(s0:derives G(raw P Shift[Zero;A;srt c]))by(eapply ArithmeticFactTransport.transport;[|exact sh];eqs).
 eapply transitivity;[exact eq0|apply symmetry;exact(ArithmeticSelectedCodomainLeaves.sort_input G _ _ _ Zero A c(original_model _ _ mp)s0)].
Qed.
Lemma context G P M n D A ca (mp:derives G(conditions P))(im:derives G(inc P M))(dom:derives G(ty P n D A(srt ca))):derives G(wf M n D).
Proof. eapply(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Wf _ im).
 exact(ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mp)dom). Qed.

Theorem sort G X K M r v n D A B name d U V s x H len y ca
 (P:=obs X)(mp:derives G(conditions P))(mm:derives G(conditions M))(im:derives G(inc P M))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(idx:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))(fr0:derives G(fr r))
 (cn:derives G(Le(normal_bound P)v))(bs:derives G(Le(iterate 256 v)(syntax_bound M)))(bn:derives G(Le(iterate 256 v)(normal_bound M)))
 (dom:derives G(ty P n D A(srt ca)))(inner:derives G(orig X(Succ n)(xt D(pi A B))(var name)(srt d)(pi U V)s))
 (history:derives G(next r n(srt d)x H len y)):derives G(typed M n D y A).
Proof.
 pose(part:=and_left _ _ _ (and_right _ _ _ inner)). pose(arg:=and_left _ _ _ (and_right _ _ _ part)).
 pose(sh:=ArithmeticFusedCopiedOperandTyping.domain G X K n D A B name(srt d)U V s mp mk idx inner).
 pose(old:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mp)arg).
 pose(eqA:=transitivity _ _ _ _ old (annotation G P A(s 0)_ mp sh(symmetry _ _ _ old))).
 pose(coords:=fun k=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[n;D;A;srt ca]k dom)cn).
 pose(cap:=ArithmeticSortEndpointTyping.funding G M P v n D d mm mp bs bn(coords 0)(coords 1)
   (transitive _ _ _ _ (ArithmeticSourceBetaSort.code _ _ _ _ _ _ arg)cn)).
 pose(val:=ArithmeticSortEndpointTyping.any_context G M P n D(Succ n)(xt D(pi A B))d(s 0)cap(context _ _ _ _ _ _ _ mp im dom)arg).
 pose(eqy:=symmetry _ _ _ (ArithmeticSourceBetaSort.pinned G M r n(srt d)d x H len y mm fr0 (eq_reflexivity _ _)(and_right _ _ _ val)history)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ val)]|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ val)]];eqs.
Qed.

Theorem product G X K M r v n D A B name d e U V s x H len y ca
 (P:=obs X)(arg:=pi(srt d)(srt e))(mp:derives G(conditions P))(mm:derives G(conditions M))(im:derives G(inc P M))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(idx:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))(fr0:derives G(fr r))
 (cn:derives G(Le(normal_bound P)v))(bs:derives G(Le(iterate 384 v)(syntax_bound M)))(bn:derives G(Le(iterate 384 v)(normal_bound M)))
 (dom:derives G(ty P n D A(srt ca)))(inner:derives G(orig X(Succ n)(xt D(pi A B))(var name)arg(pi U V)s))
 (history:derives G(next r n arg x H len y)):derives G(typed M n D y A).
Proof.
 pose(part:=and_left _ _ _ (and_right _ _ _ inner)). pose(ty0:=and_left _ _ _ (and_right _ _ _ part)).
 pose(fn:=ArithmeticFusedZeroHead.second G P ArithmeticBinaryConstructors.AppNode(Succ n)(var name)arg mp
   (and_left _ _ _ (and_left _ _ _ inner))).
 pose(sh:=ArithmeticFusedCopiedOperandTyping.domain G X K n D A B name arg U V s mp mk idx inner).
 pose(coords:=fun k=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G _ _ ArithmeticNormalizedProgram.Typing[n;D;A;srt ca]k dom)cn).
 assert(resources:derives G(ArithmeticFusedSourceLiteralProduct.resources P M v n D))by
   (repeat first[exact mp|exact mm|exact im|exact cn|exact bs|exact bn|exact(coords 0)|exact(coords 1)|apply and_intro]).
 pose(value:=ArithmeticFusedSourceLiteralProduct.endpoint G P M r v n D(pi A B)x arg(s 0)d e H len y resources fr0
   (context _ _ _ _ _ _ _ mp im dom)fn ty0(eq_reflexivity _ _)history).
 assert(eqA:derives G(Eq(s 0)A)).
 { eapply (ArithmeticBetaProductTyping.sort G P(Succ n)(xt D(pi A B))(srt d)(srt e)(s 0)_ mp ty0).
   intros J f c cv m code num;cbn [rename_formula].
   pose proof(m _ mp)as m1;rewrite conditions_rename in m1.
   pose proof(m _ sh)as s1;rewrite fact_rename in s1.
   exact(annotation J(rename_parameters f P)(rn f A)(rn f(s 0))c m1 s1 code). }
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ value)];eqs|exact(and_right _ _ _ value)].
Qed.
End ArithmeticFusedCopiedSortOperand.
Print Assumptions ArithmeticFusedCopiedSortOperand.sort.
Print Assumptions ArithmeticFusedCopiedSortOperand.product.
