(** An original variable applied to a variable cannot use the same declaration
    twice. At any retained cutoff the actual operand is copied, and every
    digit of its physical sweep history names the same residual variable. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticLookupFunctionality ArithmeticSelectedVariableClassifier ArithmeticRankedSubstitutionVariable
 ArithmeticReadbackParallelLeaves ArithmeticReadbackParallelAtomic ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticFusedMarkedOperandHistory
 ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFusedSpineImages.
Module ArithmeticFusedRetainedVariableArgument.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.

Lemma distinct G Q n C k name arg U V (mq:derives G(conditions Q))(callee:derives G(raw Q Natural[name;k]))
 (operand:derives G(raw Q Natural[arg;k]))(fn:derives G(ty Q n C(var name)(pi U V)))(app_arg:derives G(ty Q n C(var arg)U)):derives G Bot.
Proof.
 pose(eq0:=ArithmeticLookupFunctionality.lookup_unique G _ _ C k(pi U V)U(original_model _ _ mq)
   (and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ mq callee fn))
   (and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ mq operand app_arg))).
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply right_equality;[exact eq0|apply ArithmeticBinaryConstructors.first_bound]].
Qed.

Lemma digit G p n x last len L j y code (fp:derives G(frame p))(at0:derives G(pos p n x last len L j y))(e:derives G(Eq x(var code))):
 derives G(Eq y(var code)).
Proof.
 pose(h:=and_left _ _ _ at0).
 assert(fixed0:derives G(hist(p 0)(p 5)n(var code)last len L)).
 { apply and_intro;[field h|apply and_intro;[field h|apply and_intro;[field h|apply and_intro;[|field h]]]].
   eapply ArithmeticLambdaWorkerProfile.digit_value;[exact e|exact(ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ h)]. }
 exact(ArithmeticReadbackParallelLeaves.digit G p n true code last len L j y fp fixed0
  (and_left _ _ _ (and_right _ _ _ at0))(and_right _ _ _ (and_right _ _ _ at0))).
Qed.

Definition copied G Q n C k u name arg U V x p d last len L j y Z
 (mq:derives G(conditions Q))(fp:derives G(frame p))(idx:derives G(raw Q Natural[name;k]))
 (fn:derives G(ty Q n C(var name)(pi U V)))(app_arg:derives G(ty Q n C(var arg)U))
 (sub:derives G(raw Q Substitute[k;u;var arg;x]))(at0:derives G(pos p d x last len L j y))
 (use:forall J f (older:bool) i code,mv G J f->
  derives J(raw(rename_parameters f Q)Natural[code;i])->
  derives J(if older then Le(rn f k)i else Le(Succ i)(rn f k))->
  derives J(Le(Succ(if older then Succ i else i))(rn f n))->
  derives J(raw(rename_parameters f Q)Lookup[rn f C;if older then Succ i else i;rn f U])->
  derives J(Eq(rn f x)(var code))->derives J(Eq(rn f y)(var code))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(ArithmeticRankedSubstitutionVariable.indices G _ _ k u arg x _ (original_model _ _ mq)sub).
 - intros J f older i code m old guard numeric e.
   pose proof(m _ app_arg)as aa;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in aa.
   pose(lookup:=ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ ltac:(lift m mq conditions_rename)old aa).
   exact(use J f older i code m numeric guard(and_left _ _ _ lookup)(and_right _ _ _ lookup)e
     (digit J(rr f p)(rn f d)(rn f x)(rn f last)(rn f len)(rn f L)(rn f j)(rn f y)code
      ltac:(lift m fp ArithmeticParallelPassObservation.frame_rename)ltac:(lift m at0 ArithmeticFusedMarkedOperandHistory.position_ren)e)).
 - intros J f m numeric _;apply false_elim.
   pose proof(m _ fn)as ff;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename in ff.
   pose proof(m _ app_arg)as aa;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in aa.
   exact(distinct J(rename_parameters f Q)(rn f n)(rn f C)(rn f k)(rn f name)(rn f arg)(rn f U)(rn f V)
     ltac:(lift m mq conditions_rename)ltac:(lift m idx fact_rename)numeric ff aa).
Qed.
End ArithmeticFusedRetainedVariableArgument.
Print Assumptions ArithmeticFusedRetainedVariableArgument.copied.
