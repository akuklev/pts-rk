(** In a typed selected call the argument cannot be another occurrence
    of the very same variable. A variable argument therefore takes
    a retained substitution branch and keeps its original mark. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingFunctionality
 ArithmeticBinaryConstructors ArithmeticNaturalInjectivity ArithmeticSubstitutionVariableGuards ArithmeticCallCongruence ArithmeticCallSyntax ArithmeticArgumentPruning
 ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopyChoice ArithmeticOccurrenceVariableAction ArithmeticOccurrenceCopyDescent
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopySpineTerminal ArithmeticSelectedStampWitness ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedVariableOperand.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pick:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation var:=(unary TVar).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation atom:=ArithmeticFusedOccurrenceCopySpineTerminal.atom.
Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Lemma distinct G X n D f x C o (table:derives G(conditions(obs X)))(source:derives G(orig X n D f x C o)):derives G(Not(Eq f x)).
Proof.
 apply imp_intro.
 assert(funty:derives G(ty(obs X)n D f(binary TPi(o 0)(o 1))))by(field (and_left _ _ _ source)).
 assert(argty:derives G(ty(obs X)n D x(o 0)))by(field (and_left _ _ _ source)).
 assert(same:derives(Eq f x::G)(ty(obs X)n D x(binary TPi(o 0)(o 1)))).
 { eapply ArithmeticFactTransport.transport;[|apply under;exact funty];repeat first[split|apply eq_reflexivity|apply here|exact tt]. }
 pose(eqT:=ArithmeticTypingFunctionality.type_unique _ _ _ _ _ n D x(o 0)(binary TPi(o 0)(o 1))
   (under _ _ _ (original_model _ _ table))(under _ _ _ (normal_model _ _ table))(under _ _ _ argty)same).
 exact(ArithmeticSubstitutionVariableGuards.strict_equal _ _ _ (ArithmeticBinaryConstructors.first_bound _ TPi(o 0)(o 1))eqT).
Qed.
Lemma named G p k f c (machine:derives G(cm p))(selected:derives G(pick p k f))(index:derives G(num p c k)):derives G(Eq f(var c)).
Proof.
 eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language G true p k f Zero Zero Zero);[exact selected|].
 intros K g s ext fit data;cbn[rename_formula];rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof(ext _ (and_left _ _ _ machine))as raw;rewrite ArithmeticCheckerFacts.model_rename in raw.
 pose proof(ext _ index)as id;unfold num in id;rewrite ArithmeticCheckerFacts.fact_rename in id.
 eapply transitivity;[exact(and_left _ _ _ data)|].
 unfold var,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
 eapply ArithmeticNaturalInjectivity.natural_injective;[exact raw|exact(and_right _ _ _ data)|exact id].
Qed.
Theorem copy G X p n D f x C o k y m u b c (table:derives G(conditions(obs X)))(source:derives G(orig X n D f x C o))
 (machine:derives G(cm p))(selected:derives G(pick p k f))(action:derives G(cp p k y m x(o 12)u b))(variable:derives G(Eq x(var c))):
 derives G(And(atom u)(Eq b(o 12))).
Proof.
 pose(neq:=distinct G X n D f x C o table source).
 assert(on_var:derives G(cp p k y m(var c)(o 12)u b)).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact action]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact action]];
   repeat first[split|apply eq_reflexivity|exact variable|exact tt]. }
 eapply(ArithmeticOccurrenceVariableAction.copy G p k y m c(o 12)u b _ machine on_var);intros J g ext;split.
 - intros z ez el;cbn[rename_formula];rewrite ArithmeticFusedOccurrenceCopySpineTerminal.atom_ren.
   apply and_intro;[exact(ArithmeticFusedOccurrenceCopySpineTerminal.variable _ _ _ ez)|exact el].
 - intros index ey em;apply false_elim;eapply imp_elim;[exact(ext _ neq)|].
   pose proof(ext _ machine)as mc;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mc.
   pose proof(ext _ selected)as sel;rewrite ArithmeticFusedOccurrenceCopyChoice.picked_ren in sel.
   pose proof(ext _ variable)as ex;cbn[rename_formula]in ex;rewrite ArithmeticArgumentPruning.unary_rename in ex.
   eapply transitivity;[exact(named J(ren g p)(rn g k)(rn g f)(rn g c)mc sel index)|apply symmetry;exact ex].
Qed.
End ArithmeticDevelopedVariableOperand.
Print Assumptions ArithmeticDevelopedVariableOperand.copy.
