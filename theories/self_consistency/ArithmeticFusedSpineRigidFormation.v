(** Original component reads determine the caller's formation codes at any
    operand grade when the exposed source product has a literal sort tail,
    or has a literal sort domain and its whole grade is at least two. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticRankedLookupInterfaces ArithmeticSourceModelWitnesses
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedMarkedCallerReturn
 ArithmeticFusedSpineProductFormation ArithmeticFusedSelectedResultCaptured ArithmeticFusedSelectedResultComponents
 ArithmeticTypedSourceTransfer ArithmeticTypedSourcePackets ArithmeticRankStampGrade ArithmeticMaximumFunctionality
 ArithmeticFactTransport ArithmeticWorkerBodyLabelledLambda ArithmeticFusedPathDeclarationSquareRows.
Module ArithmeticFusedSpineRigidFormation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort). Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Abbreviation maxv:=ArithmeticMaximumFunctionality.view. Local Abbreviation two:=(Succ(Succ Zero)).

Lemma maximum G X n D f a L H o ca x cb y
 (mx:derives G(ready X))(source:derives G(orig X n D f a(pi L H)o))
 (after:derives G(grades(obs X)n D L H ca x cb y)):derives G(maxv(Succ x)y(o 5)).
Proof.
 pose(src:=and_left _ _ _ (and_right _ _ _ source)).
 eapply ArithmeticRankStampGrade.product_value;[exact(and_left _ _ _ mx)|field src|exact(and_left _ _ _ after)|
   exact(and_right _ _ _ after)|apply and_intro;field src].
Qed.

Theorem tail G X M n D f a L H o U level ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (source:derives G(orig X n D f a(pi L H)o))(shape:derives G(Eq(o 1)(pi U(srt level))))
 (after:derives G(grades(obs X)n D L H ca x cb y)):
 derives G(grades M(Succ n)(xt D(o 0))U(srt level)ca x cb y).
Proof.
 pose(Q:=obs X). pose(mq:=and_left _ _ _ mx). pose(src:=and_left _ _ _ (and_right _ _ _ source)).
 assert(sub:ArithmeticFusedPathDeclarationSquareRows.witness G Substitute [Zero;a;pi U(srt level);o 6]).
 { exists(syntax_bound Q),(syntax_table Q);split;[exact(original_model _ _ mq)|].
   assert(raw:derives G(fact(syntax_table Q)(Succ(syntax_bound Q))Substitute[Zero;a;o 1;o 6]))by field src.
   eapply ArithmeticFactTransport.transport;[|exact raw];repeat first[split|apply eq_reflexivity|exact shape|exact tt]. }
 pose(fixed:=ArithmeticFusedSelectedResultCaptured.read_sort_tail G Q n a (o 6)(o 7)L H U level mq sub ltac:(field src)).
 pose(z0:=ArithmeticFusedSelectedResultCaptured.sort_grade _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ mq)(and_right _ _ _ after)fixed).
 pose(tot:=ArithmeticFusedSelectedResultCaptured.zero_tail _ _ _ _ (maximum G X n D f a L H o ca x cb y mx source after)z0).
 eapply (ArithmeticFusedSpineProductFormation.certify_by G X M n D f a L H o U(srt level)ca x cb y mx mm space source shape after).
 intros J g da i db j m before cost. rewrite ArithmeticArgumentPruning.unary_rename in before.
 pose(mc:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 pose(z1:=ArithmeticFusedSelectedResultCaptured.sort_grade _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ mc)
   (and_right _ _ _ before)(eq_reflexivity _ _)).
 pose(t1:=ArithmeticFusedSelectedResultCaptured.zero_tail _ _ _ _ (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ mc)cost)z1).
 apply and_intro;[eapply imp_elim;[apply arithmetic,successor_injective|eapply transitivity;[apply symmetry;exact(m _ tot)|exact t1]]|
   eapply transitivity;[exact(m _ z0)|apply symmetry;exact z1]].
Qed.

Theorem domain G X M n D f a L H o level V ca x cb y
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (source:derives G(orig X n D f a(pi L H)o))(shape:derives G(Eq(o 1)(pi(srt level)V)))
 (high:derives G(Le two(o 5)))(after:derives G(grades(obs X)n D L H ca x cb y)):
 derives G(grades M(Succ n)(xt D(o 0))(srt level)V ca x cb y).
Proof.
 pose(mq:=and_left _ _ _ mx).
 pose(fixed:=ArithmeticFusedSelectedResultComponents.domain_read _ _ _ _ _ _ _ _ _ _ _ mx source shape).
 pose(z0:=ArithmeticFusedSelectedResultCaptured.sort_grade _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ mq)(and_left _ _ _ after)fixed).
 pose(tot:=ArithmeticFusedSelectedResultComponents.above_one _ _ _ _ (maximum G X n D f a L H o ca x cb y mx source after)z0 high).
 eapply (ArithmeticFusedSpineProductFormation.certify_by G X M n D f a L H o(srt level)V ca x cb y mx mm space source shape after).
 intros J g da i db j m before cost. rewrite ArithmeticArgumentPruning.unary_rename in before.
 pose(mc:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 pose(z1:=ArithmeticFusedSelectedResultCaptured.sort_grade _ _ _ _ _ _ _ _ (ArithmeticTypedSourceTransfer.joint _ _ mc)
   (and_left _ _ _ before)(eq_reflexivity _ _)).
 pose(t1:=ArithmeticFusedSelectedResultComponents.above_one _ _ _ _ (ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ mc)cost)z1(m _ high)).
 apply and_intro;[eapply transitivity;[exact(m _ z0)|apply symmetry;exact z1]|
   eapply transitivity;[apply symmetry;exact(m _ tot)|exact t1]].
Qed.
End ArithmeticFusedSpineRigidFormation.
Print Assumptions ArithmeticFusedSpineRigidFormation.tail.
Print Assumptions ArithmeticFusedSpineRigidFormation.domain.
