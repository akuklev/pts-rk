(** Partial correctness at a sort-valued return, directly from the callee
    body, its two observed reads, and typing of the observed endpoint.
    An older variable uses both literal lookup rows in the same table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticFusedCompactVariableOrigin ArithmeticFactTransport
 ArithmeticNeutralClassifierReadback ArithmeticCapturedBinderRows ArithmeticOperationLeaves ArithmeticTypingLeafValues ArithmeticRigidReadback
 ArithmeticRankedSubstitutionVariable ArithmeticSelectedVariableClassifier ArithmeticRetainedVariableLookup ArithmeticShiftCancellation ArithmeticNormalReadIdentity
 ArithmeticTypingFunctionality ArithmeticSortedHeadExclusion ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedSortCalleeLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation srt:=(unary TSort). Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation receipt Q:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac sorted_up m h:=let p:=fresh in pose proof(m _ h)as p;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in p;exact p.
Local Ltac body_up m h:=let p:=fresh in pose proof(m _ h)as p;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in p;exact p.

Lemma sort_read G Q n y t F a (mm:derives G(conditions Q))(p:derives G(receipt Q n y t F))(e:derives G(Eq t(srt a))):derives G(Eq(srt a)F).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact p|];intros J f x h m op rd;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 pose(M:=rename_parameters f Q). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M)).
 pose proof(m _ e)as sh;cbn[rename_formula]in sh;rewrite ArithmeticArgumentPruning.unary_rename in sh.
 assert(sub:derives J(raw M Substitute[Zero;rn f y;srt(rn f a);x]))by(eapply ArithmeticFactTransport.transport;[|exact op];eqs).
 pose(value:=ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ (original_model _ _ cfg)sub).
 eapply(ArithmeticRigidReadback.leaf J false);[exact(normal_model _ _ cfg)|].
 eapply ArithmeticFactTransport.transport;[|exact rd];split;[apply eq_reflexivity|split;[first[exact value|apply symmetry;exact value]|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Qed.

Theorem sort G Q n D y A t B F Z c a (mm:derives G(conditions Q))(body:derives G(ty Q(Succ n)(xt D A)t B))
 (observed:derives G(ty Q n D F(srt c)))(subject:derives G(receipt Q n y t F))(classifier:derives G(receipt Q n y B Z))(shape:derives G(Eq t(srt a))):
 derives G(Eq Z(srt c)).
Proof.
 assert(old:derives G(ty Q(Succ n)(xt D A)(srt a)B))by(eapply ArithmeticFactTransport.transport;[|exact body];eqs).
 pose(fixed0:=sort_read G Q n y t F a mm subject shape).
 assert(new:derives G(ty Q n D(srt a)(srt c)))by(eapply ArithmeticFactTransport.transport;[|exact observed];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact fixed0|split;[apply eq_reflexivity|exact tt]]]]).
 pose(before:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)old).
 pose(after:=ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mm)new).
 exact(transitivity _ _ _ _ (symmetry _ _ _ (sort_read G Q n y B Z(nc 0)mm classifier(symmetry _ _ _ before)))after).
Qed.

Theorem lambda G Q n D y t F c A b (mm:derives G(conditions Q))(seen:derives G(ty Q n D F(srt c)))
 (subject:derives G(receipt Q n y t F))(shape:derives G(Eq t(lam A b))):derives G Bot.
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact subject|];intros J f x h m op rd.
 pose(M:=rename_parameters f Q). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M)).
 pose proof(m _ shape)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename in e.
 eapply(ArithmeticCapturedBinderRows.project J M true (rn f n)Zero(rn f y)(rn f t)(rn f A)(rn f b)x h(rn f F)Bot cfg e(and_intro _ _ _ op rd)).
 intros K g raised l r dh dk L R more er ef eh shift left right.
 pose(obs:=ltac:(sorted_up m seen):derives J(ty M(rn f n)(rn f D)(rn f F)(srt(rn f c)))).
 eapply(ArithmeticSortedHeadExclusion.lambda K (rename_parameters g M)(rn g(rn f n))(rn g(rn f D))L R(rn g(rn f c)));
 [lift more cfg conditions_rename|]. pose proof(more _ obs)as old;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in old.
 eapply ArithmeticFactTransport.transport;[|exact old];eqs.
Qed.

Lemma shifted_sort G Q n y B Z c (mm:derives G(conditions Q))(sh:derives G(raw Q Shift[Zero;srt c;B]))
 (classifier:derives G(receipt Q n y B Z)):derives G(Eq Z(srt c)).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact classifier|];intros J f x h m op rd.
 pose(M:=rename_parameters f Q). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M)).
 pose proof(m _ sh)as shift;rewrite fact_rename in shift;cbn[map rename_term]in shift;rewrite ArithmeticArgumentPruning.unary_rename in shift.
 pose(e:=ArithmeticShiftCancellation.cancel _ _ _ Zero(rn f y)(srt(rn f c))(rn f B)x(original_model _ _ cfg)shift op).
 cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename;apply symmetry;eapply(ArithmeticRigidReadback.leaf J false);[exact(normal_model _ _ cfg)|].
 eapply ArithmeticFactTransport.transport;[|exact rd];eqs.
Qed.

Theorem declaration_shift G Q n D y A name B F c x h (mm:derives G(conditions Q))(arg:derives G(typed Q n D y A))
 (old:derives G(ty Q(Succ n)(xt D A)(var name)B))(seen:derives G(ty Q n D F(srt c)))
 (sub:derives G(raw Q Substitute[Zero;y;var name;x]))(rd:derives G(read Q n x h F)):
 derives G(raw Q Shift[Zero;srt c;B]).
Proof.
 eapply(ArithmeticRankedSubstitutionVariable.indices G _ _ Zero y name x _ (original_model _ _ mm)sub).
 - intros J f higher i a m number guard pred out;destruct higher.
   + pose(M:=rename_parameters f Q). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M)).
     pose proof(m _ rd)as r;rewrite ArithmeticTypedSourcePackets.read_rename in r.
     assert(r0:derives J(read M(rn f n)(var a)(rn f h)(rn f F)))by(eapply ArithmeticFactTransport.transport;[|exact r];eqs).
     pose(value:=ArithmeticRigidReadback.leaf J true _ _ _ _ _ _ _ _ _ (normal_model _ _ cfg)r0).
     pose(obs:=ltac:(sorted_up m seen):derives J(ty M(rn f n)(rn f D)(rn f F)(srt(rn f c)))).
     assert(vt:derives J(ty M(rn f n)(rn f D)(var a)(srt(rn f c))))by
       (eapply ArithmeticFactTransport.transport;[|exact obs];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact value|split;[apply eq_reflexivity|exact tt]]]]).
     pose proof(m _ old)as orig;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in orig.
     pose(parent:=ArithmeticSelectedVariableClassifier.at_index _ M _ _ _ _ _ cfg pred vt).
     pose(child:=ArithmeticSelectedVariableClassifier.at_index _ M _ _ _ _ _ cfg number orig).
     pose(shift:=ArithmeticRetainedVariableLookup.shift J _ _ (rn f D)(rn f A)i(srt(rn f c))(rn f B)(original_model _ _ cfg)(and_right _ _ _ parent)(and_right _ _ _ child)).
     rewrite fact_rename;cbn[map rename_term];rewrite ArithmeticArgumentPruning.unary_rename;exact shift.
   + apply false_elim;eapply imp_elim;[apply(ArithmeticDiscreteOrder.successor_impossible J Zero)|eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact guard]].
 - intros J f m number out. pose(M:=rename_parameters f Q). pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions M)).
   pose proof(m _ old)as orig;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in orig.
   pose(sh:=ArithmeticSelectedVariableClassifier.variable_shift _ M _ _ _ _ _ cfg number orig).
   pose proof(m _ arg)as a;rewrite ArithmeticFusedCompactVariableOrigin.typed_ren in a.
   pose proof(m _ rd)as r;rewrite ArithmeticTypedSourcePackets.read_rename in r.
   assert(r0:derives J(read M(rn f n)(rn f y)(rn f h)(rn f F)))by
     (eapply ArithmeticFactTransport.transport;[|exact r];split;[apply eq_reflexivity|split;[apply symmetry;exact out|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]).
   pose(value:=ArithmeticNormalReadIdentity.readback_identity J true _ _ _ _ _ _ _ _ (normal_model _ _ cfg)(and_right _ _ _ a)r0).
   pose(obs:=ltac:(sorted_up m seen):derives J(ty M(rn f n)(rn f D)(rn f F)(srt(rn f c)))).
   assert(vt:derives J(ty M(rn f n)(rn f D)(rn f F)(rn f A)))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ a)];eqs).
   pose(eqA:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ _ _ _ _ _ (original_model _ _ cfg)(normal_model _ _ cfg)vt obs).
   assert(s0:derives J(raw M Shift[Zero;srt(rn f c);rn f B]))by(eapply ArithmeticFactTransport.transport;[|exact sh];eqs).
   rewrite fact_rename;cbn[map rename_term];rewrite ArithmeticArgumentPruning.unary_rename;exact s0.
Qed.

Lemma variable_read G Q n D y A name B F Z c x h (mm:derives G(conditions Q))(arg:derives G(typed Q n D y A))
 (old:derives G(ty Q(Succ n)(xt D A)(var name)B))(seen:derives G(ty Q n D F(srt c)))
 (sub:derives G(raw Q Substitute[Zero;y;var name;x]))(rd:derives G(read Q n x h F))(classifier:derives G(receipt Q n y B Z)):
 derives G(Eq Z(srt c)).
Proof. exact(shifted_sort G Q n y B Z c mm(declaration_shift G Q n D y A name B F c x h mm arg old seen sub rd)classifier). Qed.

Theorem variable G Q n D y A t B F Z c name (mm:derives G(conditions Q))(arg:derives G(typed Q n D y A))
 (body:derives G(ty Q(Succ n)(xt D A)t B))(seen:derives G(ty Q n D F(srt c)))(subject:derives G(receipt Q n y t F))
 (classifier:derives G(receipt Q n y B Z))(shape:derives G(Eq t(var name))):derives G(Eq Z(srt c)).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact subject|];intros J f x h m op rd.
 pose(M:=rename_parameters f Q). pose proof(m _ shape)as e;cbn[rename_formula]in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 pose(old:=ltac:(body_up m body):derives J(ty M(Succ(rn f n))(xt(rn f D)(rn f A))(rn f t)(rn f B))).
 cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 eapply(variable_read J M(rn f n)(rn f D)(rn f y)(rn f A)(rn f name)(rn f B)(rn f F)(rn f Z)(rn f c)x h);
 [lift m mm conditions_rename|lift m arg ArithmeticFusedCompactVariableOrigin.typed_ren|eapply ArithmeticFactTransport.transport;[|exact old];eqs|
 sorted_up m seen|eapply ArithmeticFactTransport.transport;[|exact op];eqs|exact rd|lift m classifier ArithmeticNeutralClassifierReadback.receipt_ren].
Qed.
End ArithmeticFusedSortCalleeLeaves.
Print Assumptions ArithmeticFusedSortCalleeLeaves.sort.
Print Assumptions ArithmeticFusedSortCalleeLeaves.lambda.
Print Assumptions ArithmeticFusedSortCalleeLeaves.variable.
Print Assumptions ArithmeticFusedSortCalleeLeaves.declaration_shift.
