(** Classify a substituted neutral operator on its original typing stamp.
    The variable-headed alternative puts no restriction on its arguments. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedBinderInertClock ArithmeticFusedStampedSpinePrice ArithmeticFusedOccurrenceCopySpineClosed ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticNormalizedApplicationOrigin ArithmeticRankedSubstitutionVariable ArithmeticCapturedApplicationSubstitution ArithmeticNeutralSpineGrade ArithmeticTypedHeadCases ArithmeticTypedSourceFunctionHeads
 ArithmeticTypedSourceTransfer ArithmeticJointBetaInputs ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeCodes
 ArithmeticScopeConstructors ArithmeticTypedShiftLambda ArithmeticTypedEnvironment ArithmeticRankStampNodes ArithmeticTypingRowDescent ArithmeticCallBounds ArithmeticDiscreteOrder
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticContextInsertionSyntax.
Module ArithmeticFusedBinderInertPrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation basis:=ArithmeticFusedStampedSpinePrice.basis.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation coef:=ArithmeticNeutralSpineGrade.priced.
Local Abbreviation row:=ArithmeticFusedBinderInertClock.row. Local Abbreviation ans:=ArithmeticFusedBinderInertClock.answer.
Local Abbreviation input:=ArithmeticFusedBinderInertClock.input. Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture.
Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac joint m h:=let z:=fresh in pose proof(m _ h)as z;rewrite ArithmeticFusedBinderInertClock.row_ren in z;exact z.
Lemma move_inert G D x y (eq:derives G(Eq x y))(sp:derives G(inert D x)):derives G(inert D y).
Proof. pose proof(eq_subst G x y(inert(shift_term D)(Var 0)))as tr;unfold inst in tr;rewrite !ArithmeticFusedOccurrenceCopySpineClosed.inert_sub,!instantiate_shift_term in tr;exact(tr eq sp). Qed.
Definition variable G Q K N M n C k u rank D name A B x (mk:derives G(conditions K))(xb:derives G(Le x D))
 (b:basis G Q K N M n C k u rank)(typed:derives G(ty Q(Succ n)C(var name)(pi A B)))(sub:derives G(raw K k u(var name)x)):
 derives G(ans M n C rank D A B x).
Proof.
 eapply(ArithmeticRankedSubstitutionVariable.view G _ _ k u name x _ (original_model _ _ mk)sub).
 - intros J f c m eq;rewrite ArithmeticFusedBinderInertClock.answer_ren;apply or_right.
   eapply move_inert;[apply symmetry;exact eq|apply ArithmeticFusedOccurrenceCopySpineClosed.variable;eapply left_equality;[exact eq|exact(m _ xb)]].
 - intros J f m num eq;rewrite ArithmeticFusedBinderInertClock.answer_ren;apply or_left.
   eapply(b J f(rn f name)(pi(rn f A)(rn f B))m);[|exact num].
   pose proof(m _ typed)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in h;exact h.
Qed.
Definition at_call G Q K N M n C k u rank D j f a A B U V c cv d dv tr h ha t x
 (mk:derives G(conditions K))(mn:derives G(conditions N))(mm:derives G(conditions M))(incl:derives G(inc Q M))
 (xb:derives G(Le x D))(prev:derives G(row Q K N M n C k u rank D j))(fit:derives G(Le j(low Q)))
 (norm:derives G(nf N(Succ n)(app f a)))(source:derives G(mix Q N j(Succ n)C f a(pi A B)U V c cv d dv tr h ha))
 (shape:derives G(Eq t(app f a)))(sub:derives G(raw K k u t x)):derives G(ans M n C rank D A B x).
Proof.
 pose(neg:=ArithmeticJointBetaInputs.source_not_lambda _ _ _ _ _ mn norm).
 eapply(ArithmeticCapturedApplicationSubstitution.project G K k u t f a x _ mk shape sub).
 intros J g fr ar m raw_shape left right;rewrite ArithmeticFusedBinderInertClock.answer_ren.
 pose proof(m _ (and_left _ _ _ source))as old;rewrite ArithmeticFusedPathDeclarationApplicationSource.observed_ren,ArithmeticBinaryConstructors.binary_rename in old.
 pose proof(m _ neg)as nl;unfold Not in nl;cbn[rename_formula]in nl;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in nl.
 assert(child_size:derives J(Le fr(rn g D)))by(eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|eapply left_equality;[exact raw_shape|exact(m _ xb)]]).
 pose(pre:=ArithmeticFusedBinderInertClock.use J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(rename_parameters g M)
 (rn g n)(rn g C)(rn g k)(rn g u)(rn g rank)(rn g D)(rn g j)(rn g f)(rn g U)(rn g V)fr ltac:(joint m prev)
 (and_intro _ _ _ (m _ fit)(and_intro _ _ _ old(and_intro _ _ _ nl left)))child_size).
 pose(orig:=ArithmeticFusedStampedSpinePrice.original_parts _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ source).
 pose proof(m _ orig)as parts;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,ArithmeticBinaryConstructors.binary_rename in parts.
 eapply or_elim;[exact pre|apply or_left|apply or_right].
 - eapply and_right;eapply(ArithmeticNeutralSpineGrade.application _ (rename_parameters g Q)(rename_parameters g M)(rn g rank)(Succ(rn g n))(rn g C)
   (rn g f)(rn g a)(pi(rn g A)(rn g B))(rn g U)(rn g V)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g tr)(rn g h)(rn g ha));
   [apply under;lift m mm conditions_rename|apply under;lift m incl ArithmeticTypedSourceTransfer.includes_rename|apply under;exact parts|apply here].
 - eapply move_inert;[apply symmetry,under;exact raw_shape|eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[eapply left_equality;[apply under;exact raw_shape|apply under;exact(m _ xb)]|apply here]].
Qed.
End ArithmeticFusedBinderInertPrice.
Print Assumptions ArithmeticFusedBinderInertPrice.at_call.
