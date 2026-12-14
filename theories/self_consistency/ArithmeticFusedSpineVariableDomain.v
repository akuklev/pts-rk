(** The variable domain of a returned product keeps its original sort.
    When the codomain strictly dominates the successor domain grade,
    the caller's maximum determines the codomain grade as well. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticNormalizedProgram ArithmeticCapturedBinderRows
 ArithmeticFusedSortCalleeLeaves ArithmeticOriginalApplicationOccurrences ArithmeticFusedSpineProductFormation ArithmeticFusedSpineRigidFormation
 ArithmeticFusedMarkedCallerReturn ArithmeticFusedCompactVariableOrigin ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticRankedLookupInterfaces
 ArithmeticFusedZeroHead ArithmeticWorkerBodyLabelledLambda ArithmeticGreedyClassifierGrades ArithmeticFactTransport ArithmeticOperationLeaves ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticParallelPassBounds ArithmeticNaturalFunctionality ArithmeticTreeDeductions ArithmeticMaximumFunctionality.
Module ArithmeticFusedSpineVariableDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation xt:=(binary GExtend). Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers. Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation maxv:=ArithmeticMaximumFunctionality.view. Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let b:=constr:(and_right _ _ _ h)in field b].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].

Lemma component G M n D y A t x h L H name V da i ca k
 (mm:derives G(conditions M))(arg:derives G(typed M n D y A))(body:derives G(sorted M(Succ n)(xt D A)(var name)da i))
 (seen:derives G(sorted M n D L ca k))(rd:derives G(row M n Zero y t x h(pi L H)))(shape:derives G(Eq t(pi(var name)V))):
 derives G(And(Eq ca da)(Eq k i)).
Proof.
 eapply(ArithmeticCapturedBinderRows.project G M false n Zero y t(var name)V x h(pi L H)_ mm shape rd).
 intros J f raised l r dh dk U W m ex ef eh sh left right. pose(Q:=rename_parameters f M).
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions Q)).
 rewrite ArithmeticBinaryConstructors.binary_rename in ef.
 pose(dom:=ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ ef).
 pose proof(m _ body)as old;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in old.
 pose proof(m _ seen)as observed;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in observed.
 assert(value:derives J(ty Q(rn f n)(rn f D)U(srt(rn f ca))))by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ observed)];eqs).
 rewrite ArithmeticArgumentPruning.unary_rename in left.
 pose(s:=ArithmeticFusedSortCalleeLeaves.declaration_shift J Q(rn f n)(rn f D)(rn f y)(rn f A)(rn f name)(srt(rn f da))U(rn f ca)l dh
   cfg ltac:(lift m arg ArithmeticFusedCompactVariableOrigin.typed_ren)(and_left _ _ _ old)value(and_left _ _ _ left)(and_right _ _ _ left)).
 pose(eq0:=ArithmeticOperationLeaves.shift_sort_value _ _ _ _ _ _ _ (original_model _ _ cfg)s).
 pose(code:=symmetry _ _ _ (ArithmeticTreeDeductions.unary_injective _ _ _ _ eq0)).
 apply and_intro;[exact code|]. eapply ArithmeticNaturalFunctionality.natural_unique;[exact(original_model _ _ cfg)| |exact(and_right _ _ _ old)].
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ observed)];eqs.
Qed.

Theorem price G X M n D f y L H o name V da i ca k
 (mx:derives G(ready X))(mm:derives G(conditions M))(incl:derives G(inc(obs X)M))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi(var name)V)))
 (before:derives G(sorted M(Succ n)(xt D(o 0))(var name)da i))(after:derives G(sorted(obs X)n D L ca k)):
 derives G(And(Eq ca da)(Eq k i)).
Proof.
 pose(Q:=obs X). pose(inputs:=and_left _ _ _ (and_right _ _ _ source)).
 assert(arg:derives G(typed M n D y(o 0))).
 {apply and_intro.
  - eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Typing _ incl);field inputs.
  - eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.Normal _ incl).
    exact(and_right _ _ _ (ArithmeticFusedZeroHead.children G Q ArithmeticBinaryConstructors.AppNode n f y(and_left _ _ _ mx)(and_left _ _ _ (and_left _ _ _ source)))). }
 eapply(component G M n D y(o 0)(o 1)(o 6)(o 7)L H name V da i ca k mm arg before
  (ArithmeticGreedyClassifierGrades.lift_sort _ _ _ _ _ _ _ _ incl after));[apply and_intro|exact shape].
 - eapply(ArithmeticTypedSourceTransfer.numeric G Q M Substitute _ incl);field inputs.
 - eapply(ArithmeticTypedSourceTransfer.auxiliary G Q M ArithmeticNormalizedProgram.ReadN _ incl);field inputs.
Qed.

Lemma dominant G a b v (mx:derives G(maxv a b v))(strict:derives G(Le(Succ a)v)):derives G(Eq v b).
Proof. eapply or_elim;[exact(and_right _ _ _ (and_right _ _ _ mx))| |apply here].
 apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|eapply right_equality;[apply here|apply under;exact strict]].
Qed.

Theorem both G X M n D f y L H o name V ca k cb j
 (mx:derives G(ready X))(mm:derives G(conditions M))(space:derives G(covers M(obs X)))
 (source:derives G(orig X n D f y(pi L H)o))(shape:derives G(Eq(o 1)(pi(var name)V)))
 (after:derives G(grades(obs X)n D L H ca k cb j))(strict:derives G(Le(Succ(Succ k))(o 5))):
 derives G(grades M(Succ n)(xt D(o 0))(var name)V ca k cb j).
Proof.
 pose(incl:=ArithmeticFusedMarkedCallerReturn.include_source _ _ _ (and_left _ _ _ mx)mm space).
 pose(max0:=ArithmeticFusedSpineRigidFormation.maximum G X n D f y L H o ca k cb j mx source after).
 pose(tail0:=dominant _ _ _ _ max0 strict).
 eapply(ArithmeticFusedSpineProductFormation.certify_by G X M n D f y L H o(var name)V ca k cb j mx mm space source shape after).
 intros J g a i b l m parts cost. rewrite ArithmeticArgumentPruning.unary_rename in parts.
 pose proof(m _ source)as src;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticBinaryConstructors.binary_rename in src.
 pose proof(m _ shape)as e;cbn[rename_formula]in e;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in e.
 pose proof(m _ after)as out;rewrite ArithmeticRankedLookupInterfaces.grades_ren in out.
 pose(cfg:=ltac:(lift m mm conditions_rename):derives J(conditions(rename_parameters g M))).
 pose(v:=price J (ArithmeticSelectedStampWitness.ren g X)(rename_parameters g M)(rn g n)(rn g D)(rn g f)(rn g y)(rn g L)(rn g H)(act g o)(rn g name)(rn g V)
   a i(rn g ca)(rn g k)ltac:(lift m mx ArithmeticSelectedStampLeaves.ready_ren)cfg ltac:(lift m incl ArithmeticTypedSourceTransfer.includes_rename)
   src e(and_left _ _ _ parts)(and_left _ _ _ out)).
 pose(eq0:=and_right _ _ _ v). pose(bound:=ArithmeticMaximumFunctionality.maximum_view _ _ _ _ _ _ _ (original_model _ _ cfg)cost).
 assert(hi:derives J(Le(Succ(Succ i))(rn g(o 5))))by(eapply left_equality;[apply successor,successor;exact eq0|exact(m _ strict)]).
 apply and_intro;[exact eq0|eapply transitivity;[apply symmetry;exact(m _ tail0)|exact(dominant _ _ _ _ bound hi)]].
Qed.
End ArithmeticFusedSpineVariableDomain.
Print Assumptions ArithmeticFusedSpineVariableDomain.price.
Print Assumptions ArithmeticFusedSpineVariableDomain.both.
