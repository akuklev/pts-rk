(** The original declaration accounts for every operator which can fire.
    The alternative is a certified variable spine at the actual copy bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment
 ArithmeticFusedBinderInertClock ArithmeticFusedBinderInertPrice ArithmeticFusedStampedSpinePrice ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticTypedHeadCases ArithmeticTypedSourceFunctionHeads ArithmeticTypedSourceTransfer ArithmeticTypedShiftLambda ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint ArithmeticTypingRowDescent
 ArithmeticScopeConstructors ArithmeticCallBounds.
Module ArithmeticFusedBinderInertOperators.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation basis:=ArithmeticFusedStampedSpinePrice.basis.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation low:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation row:=ArithmeticFusedBinderInertClock.row. Local Abbreviation ans:=ArithmeticFusedBinderInertClock.answer.
Local Abbreviation input:=ArithmeticFusedBinderInertClock.input. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac basis_later m b:=exact(ArithmeticFusedStampedSpinePrice.basis_up _ _ _ _ _ _ _ _ _ _ _ _ m b).
Local Ltac lift_typing m t:=let h:=fresh in pose proof(m _ t)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in h;exact h.

Lemma application G Q K N M n C k u rank D j t A B x f a (mq:derives G(conditions Q))(mk:derives G(conditions K))
 (mn:derives G(conditions N))(mm:derives G(conditions M))(incl:derives G(inc Q M))(prev:derives G(row Q K N M n C k u rank D j))
 (req:derives G(input Q K N n C k u(Succ j)t A B x))(room:derives G(Le x D))(shape:derives G(Eq t(app f a))):
 derives G(ans M n C rank D A B x).
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ req)). pose(norm:=and_right _ _ _ (and_left _ _ _ old)).
 pose(sub:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ req))).
 pose(fit:=and_left _ _ _ req).
 eapply(ArithmeticFusedPathDeclarationApplicationSource.descend_mixed G Q N j(Succ n)C t(pi A B)f a _ mq fit mn norm
 (and_intro _ _ _ (and_left _ _ _ (and_left _ _ _ old))(and_right _ _ _ old))shape).
 intros J g U V c cv d dv tr hc ha m src;rewrite ArithmeticFusedBinderInertClock.answer_ren.
 rewrite ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(m _ shape)as eq;cbn[rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
 eapply(ArithmeticFusedBinderInertPrice.at_call J(rename_parameters g Q)(rename_parameters g K)(rename_parameters g N)(rename_parameters g M)
 (rn g n)(rn g C)(rn g k)(rn g u)(rn g rank)(rn g D)(rn g j)(rn g f)(rn g a)(rn g A)(rn g B)U V c cv d dv tr hc ha(rn g t)(rn g x));
 [lift m mk conditions_rename|lift m mn conditions_rename|lift m mm conditions_rename|lift m incl ArithmeticTypedSourceTransfer.includes_rename|
 exact(m _ room)|lift m prev ArithmeticFusedBinderInertClock.row_ren|apply ArithmeticCallBounds.forget_successor;exact(m _ fit)| |exact src|exact eq|lift m sub fact_rename].
 eapply ArithmeticFactTransport.transport;[|lift m norm ArithmeticHereditaryNormalSyntax.normal_rename];eqs.
Qed.

Lemma point G Q K N M n C k u rank D j t A B x (mq:derives G(conditions Q))(mk:derives G(conditions K))(mn:derives G(conditions N))
 (mm:derives G(conditions M))(incl:derives G(inc Q M))(b:basis G Q K N M n C k u rank)(prev:derives G(row Q K N M n C k u rank D j))
 (req:derives G(input Q K N n C k u(Succ j)t A B x))(room:derives G(Le x D)):derives G(ans M n C rank D A B x).
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ req)). pose(typed:=and_left _ _ _ (and_left _ _ _ old)).
 pose(neg:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ req))). pose(sub:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ req))).
 eapply(ArithmeticTypedHeadCases.cases G Q(Succ n)C t(pi A B)_ mq typed).
 - intros J f isvar c m eq;rewrite ArithmeticFusedBinderInertClock.answer_ren.
   pose proof(m _ typed)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in h.
   destruct isvar.
   + eapply(ArithmeticFusedBinderInertPrice.variable J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rename_parameters f M)
     (rn f n)(rn f C)(rn f k)(rn f u)(rn f rank)(rn f D)c(rn f A)(rn f B)(rn f x));[lift m mk conditions_rename|exact(m _ room)|basis_later m b| |].
     * eapply ArithmeticFactTransport.transport;[|exact h];eqs.
     * eapply ArithmeticFactTransport.transport;[|lift m sub fact_rename];eqs.
   + apply false_elim;eapply(ArithmeticTypedSourceFunctionHeads.impossible_sort J(rename_parameters f Q)(Succ(rn f n))(rn f C)c(rn f A)(rn f B));
     [lift m mq conditions_rename|eapply ArithmeticFactTransport.transport;[|exact h];eqs].
 - intros J f kind a z m eq;rewrite ArithmeticFusedBinderInertClock.answer_ren;destruct kind.
   + apply false_elim;eapply(ArithmeticTypedSourceFunctionHeads.impossible_product J(rename_parameters f Q)(Succ(rn f n))(rn f C)a z(rn f A)(rn f B));
     [lift m mq conditions_rename|eapply ArithmeticFactTransport.transport;[|lift_typing m typed];eqs].
   + apply false_elim;pose proof(m _ neg)as no;unfold Not in no;cbn[rename_formula]in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no.
     eapply imp_elim;[exact no|eapply ArithmeticTypedShiftLambda.shape_equal;[apply symmetry;exact eq|apply ArithmeticTypedEnvironment.lambda_intro]].
   + eapply(application J(rename_parameters f Q)(rename_parameters f K)(rename_parameters f N)(rename_parameters f M)
     (rn f n)(rn f C)(rn f k)(rn f u)(rn f rank)(rn f D)(rn f j)(rn f t)(rn f A)(rn f B)(rn f x)a z);
     [lift m mq conditions_rename|lift m mk conditions_rename|lift m mn conditions_rename|lift m mm conditions_rename|lift m incl ArithmeticTypedSourceTransfer.includes_rename|
      lift m prev ArithmeticFusedBinderInertClock.row_ren|lift m req ArithmeticFusedBinderInertClock.input_ren|exact(m _ room)|exact eq].
Qed.
Theorem all_rows G Q K N M n C k u rank D (mq:derives G(conditions Q))(mk:derives G(conditions K))(mn:derives G(conditions N))
 (mm:derives G(conditions M))(incl:derives G(inc Q M))(b:basis G Q K N M n C k u rank):
 derives G(All(ArithmeticFusedBinderInertClock.property Q K N M n C k u rank D)).
Proof.
 apply ArithmeticFusedBinderInertClock.induction;intros J f j m prev;apply ArithmeticFusedBinderInertClock.intro;intros L g t A B x more req room.
 pose(fg:=fun i=>g(f i)). pose(both:=join _ _ _ _ _ m more).
 rewrite !ArithmeticCapturedBetaEndpoint.model_comp in req|-*;repeat rewrite ArithmeticCapturedBetaEndpoint.model_comp in req;cbn[rename_term]in req;repeat rewrite rename_term_comp in req;repeat rewrite rename_term_comp.
 pose proof(more _ prev)as prior;rewrite ArithmeticFusedBinderInertClock.row_ren,!ArithmeticCapturedBetaEndpoint.model_comp in prior;repeat rewrite rename_term_comp in prior.
 eapply(point L(rename_parameters fg Q)(rename_parameters fg K)(rename_parameters fg N)(rename_parameters fg M)(rn fg n)(rn fg C)(rn fg k)(rn fg u)(rn fg rank)(rn fg D)(rn g j)t A B x);
 [lift both mq conditions_rename|lift both mk conditions_rename|lift both mn conditions_rename|lift both mm conditions_rename|lift both incl ArithmeticTypedSourceTransfer.includes_rename|
 basis_later both b|exact prior|exact req|cbn[rename_term]in room;rewrite rename_term_comp in room;exact room].
Qed.
End ArithmeticFusedBinderInertOperators.
Print Assumptions ArithmeticFusedBinderInertOperators.all_rows.
