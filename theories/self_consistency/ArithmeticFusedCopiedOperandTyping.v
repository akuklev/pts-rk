(** Typing the normalized copy at its own observed classifier suffices.
    At the selected variable, original lookup makes its domain a shift of
    the actual callee annotation. Every physical classifier history then
    ends at that annotation, including a history with no residual passes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDomainSyntax ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticGuardedArgumentEndpoint
 ArithmeticSelectedSubstitutionLeaves ArithmeticShiftCancellation ArithmeticParallelNormalEndpoint ArithmeticSelectedVariableClassifier ArithmeticFusedSymbolicInnerClassifier
 ArithmeticFusedSymbolicSelectedAlignment ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticOriginalApplicationOccurrences
 ArithmeticSelectedStampWitness ArithmeticFusedCompactVariableOrigin ArithmeticSourceModelWitnesses ArithmeticFusedMarkedOperandHistory
 ArithmeticFusedCopiedOperandPosition ArithmeticLiftedPassConstructors ArithmeticRetainedRouteSyntax ArithmeticFusedSymbolicSelectedFire
 ArithmeticParallelPassBounds ArithmeticSelectedSourceHistories ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedCopiedOperandTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation raw P o xs:=(fact(syntax_table P)(Succ(syntax_bound P))o xs). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation pos:=ArithmeticFusedMarkedOperandHistory.position. Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation src:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar). Local Abbreviation xt:=(binary GExtend). Local Abbreviation pass:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation hit:=ArithmeticFusedSymbolicSelectedFire.joined. Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.

Lemma domain G X K n E A B c x U V s (mp:derives G(conditions(obs X)))(mk:derives G(ArithmeticOccurrenceCopyDescent.models K))
 (idx:derives G(ArithmeticOccurrenceVariableAction.num K c Zero))(inner:derives G(src X (Succ n)(xt E(pi A B))(var c)x(pi U V)s)):
 derives G(raw(obs X)Shift [Zero;A;s 0]).
Proof.
 pose (fn:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ inner))).
 pose (actual:=ArithmeticFusedSymbolicSelectedAlignment.source_number G (obs X)(Succ n)(xt E(pi A B))c (pi(s 0)(s 1))K Zero mp fn mk idx).
 pose (sh:=ArithmeticSelectedVariableClassifier.variable_shift G (obs X)n E(pi A B)c(pi(s 0)(s 1))mp actual fn).
 exact (and_left _ _ _ (ArithmeticFusedSymbolicInnerClassifier.children G(syntax_bound(obs X))(syntax_table(obs X))Zero A B(s 0)(s 1)
   (original_model _ _ mp)sh)).
Qed.

Lemma classifier G P Q q n A old arg z len word (mp:derives G(conditions P))(mq:derives G(conditions Q))(fq:derives G(frame q))
 (normal:derives G(nf Q n A))(shift:derives G(raw P Shift [Zero;A;old]))(run:derives G(next q n old arg word len z)):derives G(Eq z A).
Proof.
 eapply (ArithmeticSelectedSubstitutionLeaves.pinned G Q q n old arg A word len z mq fq normal run).
 intros J f t m copy. pose(q1:=ren f q). pose(P1:=rename_parameters f P).
 pose(fq1:=ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename):derives J(frame q1)).
 exact (ArithmeticShiftCancellation.cross_model J (syntax_bound P1)(syntax_table P1)(q1 2)(q1 1)Zero(rn f arg)(rn f A)(rn f old)t
   (original_model _ _ ltac:(lift m mp conditions_rename))(and_left _ _ _ fq1)ltac:(lift m shift fact_rename)copy).
Qed.

Theorem at_firing G X K Q P p n E A B c x U V s body weight xl outer t tag z r left m u a x0 b0 y b v label
 budget q srcdom result word len k qtype typeword typelen actual Z
 (mx:derives G(conditions(obs X)))(mc:derives G(ArithmeticOccurrenceCopyDescent.models K))(idx:derives G(ArithmeticOccurrenceVariableAction.num K c Zero))
 (inner:derives G(src X (Succ n)(xt E(pi A B))(var c)x(pi U V)s))(mq:derives G(conditions Q))(na:derives G(nf Q n A))
 (fr:derives G(frame qtype))(readtype:derives G(next qtype n(s 0)(lam A body)typeword typelen actual))
 (child:derives G(typed P n E result actual))
 (tp:derives G(ArithmeticLiftedPassConstructors.tables(pass p)))(mat:derives G(model((pass p)3)((pass p)2)(Succ((pass p)3))))
 (firing:derives G(hit p K Zero(lam A body)weight x xl outer t tag z n body r left m u a x0 b0 y b v label))
 (fp:derives G(ArithmeticParallelPassBounds.ready budget q))(hx:derives G(seen budget q n srcdom x(lam A body)len result word))
 (positive:derives G(Eq len(Succ k)))
 (use:forall J f H,mv G J f->derives J(pos(ren f(shared budget q))(rn f n)(rn f v)(rn f result)(rn f k)H Zero(rn f result))->
   derives J(typed(rename_parameters f P)(rn f n)(rn f E)(rn f result)(rn f A))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(sh:=domain G X K n E A B c x U V s mx mc idx inner).
 pose(eq0:=classifier G (obs X) Q qtype n A (s 0)(lam A body)actual typelen typeword mx mq fr na sh readtype).
 assert (arg:derives G(typed P n E result A)).
 { apply and_intro;[|exact (and_right _ _ _ child)].
   eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ child)].
   exact (eq_reflexivity _ _,(eq_reflexivity _ _,(eq_reflexivity _ _,(eq0,tt)))). }
 eapply (ArithmeticFusedCopiedOperandPosition.at_firing G K p n A body weight x xl outer t tag z r left m u a x0 b0 y b v label
   budget q srcdom result word len k Z mc tp mat firing fp hx positive).
 intros J f H more at0;exact (use J f H more at0 ltac:(lift more arg ArithmeticFusedCompactVariableOrigin.typed_ren)).
Qed.
End ArithmeticFusedCopiedOperandTyping.
Print Assumptions ArithmeticFusedCopiedOperandTyping.classifier.
Print Assumptions ArithmeticFusedCopiedOperandTyping.at_firing.
