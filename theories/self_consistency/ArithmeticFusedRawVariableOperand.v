(** Type the actual substituted argument of a zero-headed, sort-valued
    application when both original children are variables. The raw argument
    already names the predecessor index of its original declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypedSourceLeafPackets ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticFusedCompactVariableOrigin ArithmeticFusedCopiedVariableOperand ArithmeticRankedSubstitutionVariable ArithmeticSelectedVariableClassifier
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticVariableEndpointTyping ArithmeticTypingContext
 ArithmeticAuxiliaryTypingConstructors ArithmeticTermTowerBounds ArithmeticSourceModelWitnesses ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticFactTransport ArithmeticFusedSymbolicInnerClassifier.
Module ArithmeticFusedRawVariableOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac size_up m h:=let z:=fresh in pose proof(m _ h)as z;cbn[rename_formula]in z;rewrite iterate_rename in z;exact z.
Local Opaque iterate.

Lemma predecessor G Q M v n D T A U x ar name i code ca
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(incl:derives G(inc Q M))(qs:derives G(Le(syntax_bound Q)v))(qn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 256 v)(syntax_bound M)))(bn:derives G(Le(iterate 256 v)(normal_bound M)))
 (dom:derives G(ty Q n D A(srt ca)))(old:derives G(ty Q(Succ n)(xt D T)(var name)U))
 (shift:derives G(raw Q Shift[Zero;A;U]))(domain:wit G Substitute[Zero;x;U;A])
 (idx:derives G(raw Q Natural[name;Succ i]))(pred:derives G(raw Q Natural[code;i]))(e:derives G(Eq ar(var code))):derives G(typed M n D ar A).
Proof.
 destruct domain as [W [R [mr sub]]].
 pose(lk:=ArithmeticSelectedVariableClassifier.at_index G Q(Succ n)(xt D T)name(Succ i)U mq idx old).
 pose(lower:=ArithmeticFusedCopiedVariableOperand.lower_raw G Q W R D T A U i x A mq mr sub shift(and_right _ _ _ lk)).
 pose(scope:=ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ lk)).
 pose(ctx:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mq)dom).
 pose(coords:=fun j=>transitive _ _ _ _ (ArithmeticAuxiliaryTypingConstructors.auxiliary_field G(normal_bound Q)(normal_table Q)ArithmeticNormalizedProgram.Typing[n;D;A;srt ca]j dom)qn).
 pose(num:=ArithmeticTypedSourceTransfer.numeric G Q M Natural _ incl pred).
 pose(cl:=transitive _ _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural[code;i]0 pred))qs).
 pose(cost:=ArithmeticVariableEndpointTyping.room G n D code A v(coords 0)(coords 1)cl(coords 2)).
 pose(formed:=ArithmeticVariableEndpointTyping.at_code G M n D code i A(iterate 256 v)mm
  (ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Wf _ incl ctx)num
  (ArithmeticTypedSourceTransfer.numeric G Q M Lookup _ incl lower)scope cost bs bn).
 pose(rev:=symmetry _ _ _ e);apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ formed)| |exact(and_right _ _ _ formed)];eqs.
Qed.

Theorem at_application G Q M v n D T x A B U V name arg ar ca
 (mq:derives G(conditions Q))(mm:derives G(conditions M))(incl:derives G(inc Q M))(qs:derives G(Le(syntax_bound Q)v))(qn:derives G(Le(normal_bound Q)v))
 (bs:derives G(Le(iterate 256 v)(syntax_bound M)))(bn:derives G(Le(iterate 256 v)(normal_bound M)))
 (parent:derives G(Eq T(pi A B)))(idx:derives G(raw Q Natural[name;Zero]))
 (fn:derives G(ty Q(Succ n)(xt D T)(var name)(pi U V)))(operand:derives G(ty Q(Succ n)(xt D T)(var arg)U))(dom:derives G(ty Q n D A(srt ca)))
 (domain:wit G Substitute[Zero;x;U;A])(sub:derives G(raw Q Substitute[Zero;x;var arg;ar])):derives G(typed M n D ar A).
Proof.
 pose(cx:=ArithmeticBinaryConstructors.binary_equal G GExtend D T D(pi A B)(eq_reflexivity _ _)parent).
 assert(fn0:derives G(ty Q(Succ n)(xt D(pi A B))(var name)(pi U V)))by(eapply ArithmeticFactTransport.transport;[|exact fn];eqs).
 pose(sh:=and_left _ _ _ (ArithmeticFusedSymbolicInnerClassifier.children _ _ _ Zero A B U V(original_model _ _ mq)
   (ArithmeticSelectedVariableClassifier.variable_shift G Q n D(pi A B)name(pi U V)mq idx fn0))).
 eapply(ArithmeticRankedSubstitutionVariable.indices G _ _ Zero x arg ar _ (original_model _ _ mq)sub).
 - intros J f high i code m a guard p e;destruct high.
   + pose(P:=rename_parameters f Q);pose(N:=rename_parameters f M).
     pose proof(m _ operand)as old;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in old.
     pose proof(m _ dom)as ann;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ann.
     rewrite ArithmeticFusedCompactVariableOrigin.typed_ren.
     eapply(predecessor J P N(rn f v)(rn f n)(rn f D)(rn f T)(rn f A)(rn f U)(rn f x)(rn f ar)(rn f arg)i code(rn f ca)
       ltac:(lift m mq conditions_rename)ltac:(lift m mm conditions_rename)ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename)
       (m _ qs)(m _ qn)ltac:(size_up m bs)ltac:(size_up m bn)ann old ltac:(lift m sh fact_rename)
       (ArithmeticFusedPathDeclarationNeutralSquare.wmove _ _ _ _ _ m domain)a p e).
   + apply false_elim;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible J Zero)|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact guard]].
 - intros J f m num e. pose proof(m _ fn)as fn1;pose proof(m _ operand)as op;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,
   !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in fn1,op.
   apply false_elim;eapply(ArithmeticFusedCopiedVariableOperand.same_index J(rename_parameters f Q)(Succ(rn f n))(xt(rn f D)(rn f T))(rn f name)(rn f arg)(rn f U)(rn f V));
    [lift m mq conditions_rename|lift m idx fact_rename|exact num|exact fn1|exact op].
Qed.
End ArithmeticFusedRawVariableOperand.
Print Assumptions ArithmeticFusedRawVariableOperand.at_application.
