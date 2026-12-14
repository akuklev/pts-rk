(** Invert the caller at the live typing clock. The domain exposed by its
    last rule is the domain on the registered operand, and the same stamp
    pays the predecessor at which that domain occurred. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedVariable
 ArithmeticOffsetContextData ArithmeticFusedSymbolicRecursiveTyping ArithmeticFusedCompactVariableOrigin ArithmeticNormalizedProgram
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedComponentApplicationClock ArithmeticTypingFunctionality ArithmeticTypingRowDescent ArithmeticGuardedPlateauDescent
 ArithmeticFusedOperandStamp ArithmeticFusedPathDeclarationProductRanks ArithmeticDevelopedStampPrefix ArithmeticPrefixRules ArithmeticFusedSymbolicOffsetRoot
 ArithmeticSourceModelWitnesses ArithmeticTypingOffsetParameters ArithmeticParallelPassObservation.
Module ArithmeticDevelopedRegisteredOperandClock.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation app:=(binary TApp).
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation obs:=ArithmeticFusedPathDeclarationApplicationSource.observed.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation rr:=ArithmeticParallelPassObservation.ren. Local Abbreviation room:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ofn:=ArithmeticTypingOffsetParameters.rename_parameters.

Lemma mixture_sub Q M j n E f x C U V ca i cb b raw script fee h:
 subst_formula h(mix Q M j n E f x C U V ca i cb b raw script fee)=
 mix(subst_parameters h Q)(subst_parameters h M)(st h j)(st h n)(st h E)(st h f)(st h x)(st h C)
 (st h U)(st h V)(st h ca)(st h i)(st h cb)(st h b)(st h raw)(st h script)(st h fee).
Proof.
 unfold mix,obs,ArithmeticFusedPathDeclarationApplicationSource.occurrence,ArithmeticFusedSymbolicRecursiveTyping.source,
 ArithmeticFusedCompactVariableOrigin.typed,ArithmeticGuardedPlateauDescent.key,ArithmeticNormalizedProgram.query,ArithmeticTypedSourcePackets.nat_value.
 cbn[subst_formula];rewrite !ArithmeticTypedEnvironmentSyntax.typing_subst,!ArithmeticHereditaryNormalSyntax.normal_subst,
 !ArithmeticTypingRowDescent.result_sub,!ArithmeticCallSyntax.invoke_subst,!ArithmeticCheckerFacts.fact_subst,!ArithmeticTypedSourcePackets.read_subst;
 cbn[List.map subst_term];rewrite ?ArithmeticOffsetContextData.binary_subst,?ArithmeticTypedVariable.unary_subst;reflexivity.
Qed.
Lemma domain G Q M j n E f x C U V ca i cb b raw script fee A
 (old:derives G(mix Q M j n E f x C U V ca i cb b raw script fee))(eq:derives G(Eq U A)):
 derives G(mix Q M j n E f x C A V ca i cb b raw script fee).
Proof.
 pose proof(eq_subst G U A(mix(rename_parameters S Q)(rename_parameters S M)(shift_term j)(shift_term n)(shift_term E)(shift_term f)(shift_term x)(shift_term C)
 (Var 0)(shift_term V)(shift_term ca)(shift_term i)(shift_term cb)(shift_term b)(shift_term raw)(shift_term script)(shift_term fee)))as put.
 unfold inst in put;rewrite !mixture_sub,!parameters_inst,!instantiate_shift_term in put;exact(put eq old).
Qed.

Lemma at_observer G Q N K F T R budget v r tick n E fn x C U Z (M:=dst F T R)
 (res:room G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r tick))(bound:derives G(Le tick(low Q)))
 (other:derives G(conditions N))(parent:derives G(obs Q N tick n E(app fn x)C))(arg:derives G(ty Q n E x U))
 (go:forall J h prev V ca i cb b raw script fee,mv G J h->derives J(Eq(rn h tick)(Succ prev))->
   derives J(Le prev(low(rename_parameters h Q)))->derives J(stamp(rename_parameters h Q)(rename_parameters h K)(rename_parameters h M)(ofn h F)(rn h v)(rr h r)prev)->
   derives J(mix(rename_parameters h Q)(rename_parameters h N)prev(rn h n)(rn h E)(rn h fn)(rn h x)(rn h C)(rn h U)V ca i cb b raw script fee)->
   derives J(rename_formula h Z)):derives G Z.
Proof.
 pose(mq:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 eapply(ArithmeticFusedComponentApplicationClock.at_occurrence G Q N tick n E(app fn x)C fn x Z mq other bound parent(eq_reflexivity _ _)).
 intros J h prev A V ca i cb b raw script fee more age fields.
 pose(out:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ fields)))).
 pose(cfg:=ltac:(lift more mq conditions_rename):derives J(conditions(rename_parameters h Q))).
 pose(eq:=ArithmeticTypingFunctionality.type_unique J _ _ _ _ _ _ _ _ _ (original_model _ _ cfg)(normal_model _ _ cfg)out ltac:(lift more arg ArithmeticTypedEnvironmentSyntax.typing_rename)).
 pose(res1:=ArithmeticFusedPathDeclarationProductRanks.later _ _ _ _ _ _ _ _ _ _ _ _ more res).
 pose(wide:=more _ bound).
 pose(past:=ArithmeticDevelopedStampPrefix.earlier _ _ _ _ _ _ _ _ _ _ _ res1 wide ltac:(lift more paid ArithmeticFusedOperandStamp.row_ren)).
 pose(strict:=right_equality _ _ _ _ (symmetry _ _ _ age)(reflexive J(Succ prev))).
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ past strict)as clock;rewrite ArithmeticFusedOperandStamp.inst_row in clock.
 exact(go J h prev V ca i cb b raw script fee more age (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)wide)clock
 (domain J _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fields eq)).
Qed.
Theorem at_caller G Q K F T R budget v r tick n E fn x C U Z (M:=dst F T R)
 (res:room G Q K M F T R budget v r)(paid:derives G(stamp Q K M F v r tick))(bound:derives G(Le tick(low Q)))
 (parent:derives G(obs Q M tick n E(app fn x)C))(arg:derives G(ty Q n E x U))
 (go:forall J h prev V ca i cb b raw script fee,mv G J h->derives J(Eq(rn h tick)(Succ prev))->
   derives J(Le prev(low(rename_parameters h Q)))->derives J(stamp(rename_parameters h Q)(rename_parameters h K)(rename_parameters h M)(ofn h F)(rn h v)(rr h r)prev)->
   derives J(mix(rename_parameters h Q)(rename_parameters h M)prev(rn h n)(rn h E)(rn h fn)(rn h x)(rn h C)(rn h U)V ca i cb b raw script fee)->
   derives J(rename_formula h Z)):derives G Z.
Proof.
 exact(at_observer G Q M K F T R budget v r tick n E fn x C U Z res paid bound
  (ArithmeticFusedPathDeclarationProductRanks.normal res)parent arg go).
Qed.
End ArithmeticDevelopedRegisteredOperandClock.
Print Assumptions ArithmeticDevelopedRegisteredOperandClock.at_caller.
