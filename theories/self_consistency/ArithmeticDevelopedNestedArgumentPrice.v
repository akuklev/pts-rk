(** Recover the selected argument directly from the raw and stamped
    substitutions in the registered induction's beta constructor. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticTreeCodes ArithmeticSelectedStampWitness ArithmeticRankedLookupInterfaces
 ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticOriginalApplicationOccurrences ArithmeticFusedOccurrenceCopyChoice
 ArithmeticOccurrenceCopyCarrier ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyHead ArithmeticLiftedPassProgram ArithmeticLiftedPassCases
 ArithmeticLiftedPassStorage ArithmeticParallelPassObservation ArithmeticDevelopedRegisteredBeta ArithmeticStampCopyProgram
 ArithmeticDevelopedSelectedOperandIdentity ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticFusedOccurrenceCopyInterfaceUse ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformRankedNodes
 ArithmeticCapturedBinderRows ArithmeticFusedOccurrenceCopySweepCode ArithmeticDevelopedSelectedReturnTyping ArithmeticFusedOccurrenceCopySweepRows ArithmeticTypedApplication ArithmeticSubstitutionNodeView ArithmeticBinaryConstructors ArithmeticDevelopedRigidReturn
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticDevelopedRegisteredOperandCopy ArithmeticDevelopedSourcePolicy
 ArithmeticDevelopedRegisteredChildren ArithmeticDevelopedRootOperand ArithmeticDevelopedOffsetInduction ArithmeticDevelopedOffsetPrefix ArithmeticFusedOccurrenceCopyTree ArithmeticFusedSelectedPathStart.
Module ArithmeticDevelopedNestedArgumentPrice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation fs:=(nat->term). Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation copy:=ArithmeticOccurrenceCopyCarrier.fields.
Local Abbreviation actual:=ArithmeticLiftedPassCases.observations. Local Abbreviation beta:=ArithmeticLiftedPassProgram.Beta.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation price:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation model:=ArithmeticCheckerFacts.model. Local Abbreviation cm:=ArithmeticStampCopyProgram.model.
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Definition box(q:fs):=copy(q 3)(q 2)(q 5)(q 4).
Lemma origin G q (v:fs) A b (syntax:derives G(model(q 3)(q 2)(Succ(q 3))))(marks:derives G(cm(q 5)(q 2)(Succ(q 3))(q 4)))
 (step:derives G(actual q beta v))(head:derives G(Eq(v 12)(lam A b))):
 derives G(ArithmeticFusedOccurrenceCopyChoice.alternatives true(box q)Zero(v 8)(v 10)(v 11)(v 12)(v 13)).
Proof.
 pose(actions:=and_right _ _ _ (and_right _ _ _ step)).
 exact(ArithmeticFusedOccurrenceCopyChoice.at_binary G true(box q)Zero(v 8)(v 10)(v 11)(v 17)(v 12)(v 13)A b
  (and_intro _ _ _ syntax marks)(and_intro _ _ _ (and_right _ _ _ actions)(and_left _ _ _ actions))head).
Qed.
Local Ltac part h := ea_project h.
Lemma at_endpoint G X E p n fn x C o (v:fs) Aout Bout
 input mark A K k D arg raw script L H Y ca i cb j
 (Q:=obs X)(caller:derives G(orig X(Succ n)E fn x C o))
 (term_id:derives G(Eq(v 12)(v 8)))(mark_id:derives G(Eq(v 13)(v 10)))(out:derives G(Eq(v 12)(lam Aout Bout)))
 (original:derives G(row K n k arg(o 0)raw script A))(cost:derives G(Eq A(pi L H)))
 (after:derives G(grades Y n D L H ca i cb j))(pass:derives G(keeps p n input mark(v 8)(v 10)))
 (child:derives G(price Q K Y E D p n k arg(o 0)input mark(pair(v 8)(v 10)))):derives G(rd(pars p)n(v 12)(v 13)i j).
Proof.
 assert(run:derives G(row K n k arg(o 0)raw script(pi L H)))by(apply and_intro;[exact(and_left _ _ _ original)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ original)];repeat first[split|apply eq_reflexivity|exact cost|exact tt]]).
 assert(src:derives G(grades Q(Succ n)E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by(pose(h:=and_left _ _ _ caller);part h).
 pose(answer:=ArithmeticDevelopedEndpointPriceQuery.use G Q K Y E D p n k arg(o 0)input mark(pair(v 8)(v 10))(o 2)raw script(pi L H)child(and_left _ _ _ (and_left _ _ _ src))run).
 pose(read:=ArithmeticDevelopedSweepPriceQuery.use G Y n D p n(pi L H)input mark(v 8)(v 10)L H ca i cb j Aout Bout answer(transitivity _ _ _ _ (symmetry _ _ _ term_id)out)(eq_reflexivity G _)after pass).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point G(pars p)n(v 8)(v 10)(v 12)(v 13)i j term_id mark_id read).
Qed.
Lemma selected G X E p q n fn x C o (v:fs) Aout Bout
 K0 D0 z A B returned U ca0 ai cb0 bi rx h1 y1 h2 K k D arg raw script L H Y ca i cb j
 (Q:=obs X)(syntax:derives G(model(q 3)(q 2)(Succ(q 3))))(caller:derives G(orig X(Succ n)E fn x C o))
 (choice:derives G(picked(box q)Zero(v 11)))(term_id:derives G(Eq(v 12)(v 8)))(mark_id:derives G(Eq(v 13)(v 10)))(out:derives G(Eq(v 12)(lam Aout Bout)))
 (check:derives G(ArithmeticHereditaryNormalSetup.conditions K0))(lower:derives G(ArithmeticCapturedLowerEntry.row K0(ArithmeticCapturedLiteralEntry.slots n D0 z A B returned U ca0 ai cb0 bi)(v 11)rx h1 y1 h2))
 (original:derives G(row K n k arg(o 0)raw script A))(endpoint:derives G(Eq U(pi L H)))
 (after:derives G(grades Y n D L H ca i cb j))(pass:derives G(keeps p n(v 2)(v 4)(v 8)(v 10)))
 (child:derives G(price Q K Y E D p n k arg(o 0)(v 2)(v 4)(pair(v 8)(v 10)))):derives G(rd(pars p)n(v 12)(v 13)i j).
Proof.
 pose(value:=ArithmeticDevelopedSelectedReturnTyping.identity G(box q)K0(ArithmeticCapturedLiteralEntry.slots n D0 z A B returned U ca0 ai cb0 bi)(v 11)rx h1 y1 h2
  syntax check choice lower).
 pose(cost:=transitivity _ _ _ _ (symmetry _ _ _ (and_right _ _ _ value))endpoint).
 exact(at_endpoint G X E p n fn x C o v Aout Bout(v 2)(v 4)A K k D arg raw script L H Y ca i cb j caller term_id mark_id out original cost after pass child).
Qed.
Theorem at_application G X E p q n fn x C o (v:fs) Aout Bout
 K0 D0 z A B returned U ca0 ai cb0 bi rx h1 y1 h2 K k D arg raw script L H Y ca i cb j
 (Q:=obs X)(table:=ArithmeticLiftedPassStorage.fields p)
 (store:derives G(ArithmeticLiftedPassStorage.ready p q))(frame:derives G(ArithmeticParallelPassObservation.frame q))
 (step:derives G(actual table beta v))(out:derives G(Eq(v 12)(lam Aout Bout)))
 (input:derives G(Not(ArithmeticTypedEnvironmentSyntax.lambda(v 2))))(caller:derives G(orig X(Succ n)E fn x C o))
 (check:derives G(ArithmeticHereditaryNormalSetup.conditions K0))(lower:derives G(ArithmeticCapturedLowerEntry.row K0(ArithmeticCapturedLiteralEntry.slots n D0 z A B returned U ca0 ai cb0 bi)(v 11)rx h1 y1 h2))
 (original:derives G(row K n k arg(o 0)raw script A))(endpoint:derives G(Eq U(pi L H)))
 (after:derives G(grades Y n D L H ca i cb j))(child:derives G(price Q K Y E D p n k arg(o 0)(v 2)(v 4)(pair(v 8)(v 10)))):
 derives G(Or(shape true(v 11))(rd(pars p)n(v 12)(v 13)i j)).
Proof.
 pose(syntax:=ArithmeticDevelopedRegisteredBeta.raw_table _ _ _ store frame).
 pose(marks:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ store))).
 pose(ch:=origin G table v Aout Bout syntax marks step out).
 eapply or_elim;[exact ch|apply or_left,here|apply or_right].
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(data:=here K H)end.
 pose(eq0:=and_right _ _ _ (and_right _ _ _ data)).
 eapply(selected J X E p table n fn x C o v Aout Bout K0 D0 z A B returned U ca0 ai cb0 bi rx h1 y1 h2 K k D arg raw script L H Y ca i cb j).
 all:try (apply under;assumption).
 - exact(and_left _ _ _ data).
 - exact(and_left _ _ _ eq0).
 - exact(and_right _ _ _ eq0).
 - exact(ArithmeticFusedOccurrenceCopySweepRows.skip J p n(v 2)(v 4)(v 8)(v 10)(under _ _ _ input)).
Qed.
Local Abbreviation app:=(binary TApp). Local Abbreviation rn:=rename_term. Local Abbreviation lift3:=(fun i=>3+i).
Lemma application_copy G W R k x f a t (machine:derives G(model W R(Succ W)))
 (run:derives G(ArithmeticCheckerFacts.fact R(Succ W) Substitute[k;x;app f a;t])):derives G(Not(ArithmeticTypedEnvironmentSyntax.lambda t)).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3 W);[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.AppNode W R k x f a t machine run)].
 unfold ArithmeticQuantifierBlocks.raise,Not;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 match goal with |-derives (?H::?K) _=>exact(ArithmeticDevelopedRigidReturn.not_lambda (H::K) TApp(pair(Var 2)(Var 1))(rn lift3 t) ltac:(discriminate)(and_left _ _ _ (here K H)))end.
Qed.
Lemma at_copy G W R k x t u (machine:derives G(model W R(Succ W)))(source:derives G(shape false t))
 (run:derives G(ArithmeticCheckerFacts.fact R(Succ W) Substitute[k;x;t;u])):derives G(Not(ArithmeticTypedEnvironmentSyntax.lambda u)).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 t);[|exact source].
 unfold ArithmeticQuantifierBlocks.raise,Not;cbn[rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 match goal with |-derives (?H::?K) _=>pose(J:=H::K);pose(f:=fun j=>2+j);pose(more:=ArithmeticSourceModelWitnesses.under_block 2 G t H);pose(eq:=here K H)end.
 eapply(application_copy J(rn f W)(rn f R)(rn f k)(rn f x)(Var 1)(Var 0)(rn f u)).
 - pose proof(more _ machine)as cfg;rewrite ArithmeticCheckerFacts.model_rename in cfg;exact cfg.
 - pose proof(more _ run)as op;rewrite ArithmeticCheckerFacts.fact_rename in op.
   eapply ArithmeticFactTransport.transport;[|exact op];repeat first[split|apply eq_reflexivity|exact eq|exact tt].
Qed.
Lemma at_registered G X Z P w Q U0 D V C oh th (s:fs) p n t T l u a g h F L
 (paid:derives G(ArithmeticDevelopedSourcePolicy.facts X Z P w Q U0 D V C oh th))(level:derives G(Eq n(w 3)))
 (reg:derives G(ArithmeticDevelopedRegisteredChildren.entry X Z P w s t l u a T g h))
 (first:ArithmeticDevelopedOffsetInduction.bounds G p(s 4)u a)(last:ArithmeticDevelopedOffsetInduction.bounds G p n F L)
 (past:derives G(ArithmeticDevelopedOffsetPrefix.path p(ArithmeticFusedOccurrenceCopyTree.key(s 4)u a)(ArithmeticFusedOccurrenceCopyTree.key n F L)))
 (app0:derives G(shape false t)):derives G(Not(ArithmeticTypedEnvironmentSyntax.lambda F)).
Proof.
 assert(fund:derives G(ArithmeticFusedSelectedPathStart.funded X P w))by part paid.
 pose(at0:=ArithmeticDevelopedRootOperand.at_entry G X Z P w p s t T l u a g h n F L(and_left _ _ _ fund)level reg first last past).
 pose(copy0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ at0))).
 pose(cfg:=ArithmeticDevelopedRegisteredOperandCopy.copies(ArithmeticDevelopedRegisteredOperandCopy.at_grant _ _ _ _ _ _ _ _ _ _ _ _ paid)).
 exact(at_copy G _ _ _ _ t F(and_left _ _ _ cfg)app0(and_left _ _ _ copy0)).
Qed.
End ArithmeticDevelopedNestedArgumentPrice.
Print Assumptions ArithmeticDevelopedNestedArgumentPrice.at_application.
Print Assumptions ArithmeticDevelopedNestedArgumentPrice.at_registered.
