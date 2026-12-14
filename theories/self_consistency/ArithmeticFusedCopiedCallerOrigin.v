(** Price the actual copied call in the context of its original source.
    The selected variable's zero index identifies the callee sort. The
    normalized children then supply the product target at that literal sort. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallCongruence
 ArithmeticHereditaryNormalSetup ArithmeticFusedCallerProductTyping ArithmeticFusedMarkedCalleeHistory ArithmeticCapturedLiteralEntry ArithmeticFreshProductGrades
 ArithmeticLambdaCallOrigin ArithmeticLambdaGradeDecoration ArithmeticLambdaClassifierComponents ArithmeticTypedSourceProductTyping ArithmeticRankedLookupInterfaces
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOccurrenceVariableAction ArithmeticOccurrenceCopyDescent ArithmeticFusedSymbolicSelectedAlignment
 ArithmeticOriginalApplicationOccurrences ArithmeticFusedSymbolicOriginalCoordinates ArithmeticNeutralLiteralEndpoint ArithmeticNormalizedApplicationOrigin
 ArithmeticTermTowerBounds ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticNaturalModelRecovery ArithmeticFusedCompactVariableOrigin.
Module ArithmeticFusedCopiedCallerOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs.
Local Abbreviation price:=ArithmeticLambdaCallOrigin.origin. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation var:=(unary TVar).
Local Abbreviation seal:=ArithmeticLambdaGradeDecoration.typed. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation target:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation decl:=ArithmeticFusedMarkedCalleeHistory.declaration.
Local Abbreviation raw P o xs:=(fact(syntax_table P)(Succ(syntax_bound P))o xs). Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation outer:=ArithmeticNormalizedApplicationOrigin.parts. Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Abbreviation tier:=ArithmeticTermTowerBounds.iterate. Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.

Lemma declaration G X (p:nat->term) body y F H (signed:derives G(seal X(p 0)(p 1)(p 2)body(p 3)(p 4)(p 5)(p 6)(p 7)(p 8)(p 9))):
 derives G(decl(obs X)(slots (p 0)(p 1)y(p 2)(p 3)F H(p 6)(p 7)(p 8)(p 9))body).
Proof.
 pose (src:=and_right _ _ _ (and_right _ _ _ signed)). pose (comp:=and_left _ _ _ src).
 apply and_intro;[apply and_intro;apply and_intro;field comp|apply and_intro;field (and_right _ _ _ src)].
Qed.

Lemma sort_code G X K (p:nat->term) body lU lV l h r b name x U V s
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(org:derives G(price X p body lU lV l h r b))
 (signed:derives G(seal X(p 0)(p 1)(p 2)body(p 3)(p 4)(p 5)(p 6)(p 7)(p 8)(p 9)))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(hit:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))
 (inner:derives G(orig X (Succ(p 0))(ctx p)(var name)x(pi U V)s)):derives G(Eq(s 4)(p 8)).
Proof.
 pose (mx:=and_left _ _ _ ready). pose (part:=and_left _ _ _ (and_right _ _ _ inner)).
 pose (fn:=and_left _ _ _ part).
 pose (num:=ArithmeticFusedSymbolicSelectedAlignment.source_number G (obs X)(Succ(p 0))(ctx p)name (pi(s 0)(s 1))K Zero mx fn mk hit).
 pose (at0:=ArithmeticFusedSymbolicOriginalCoordinates.depth G X (Succ(p 0))(Add(Succ(p 0))Zero)(ctx p)(var name)x(pi U V)s
   (symmetry _ _ _ (arithmetic _ _ (addition_zero _)))inner).
 pose (before:=and_left _ _ _ (and_right _ _ _ at0)).
 assert (gs:derives G(grades(obs X)(Add(Succ(p 0))Zero)(ctx p)(s 0)(s 1)(s 2)(s 3)(s 4)(s 5))) by (apply and_intro;apply and_intro;field before).
 pose (eq0:=and_right _ _ _ (ArithmeticLambdaCallOrigin.at_call G X p body lU lV l h r b Zero (ctx p)name
    (s 0)(s 1)(s 2)(s 3)(s 4)(s 5)ready org ltac:(field (and_left _ _ _ org)) (and_left _ _ _ before) num gs)).
 pose (comp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ signed))).
 eapply (ArithmeticNaturalModelRecovery.cross_injective G (syntax_bound(obs X))(syntax_table(obs X))(syntax_bound(obs X))(syntax_table(obs X))
   (s 4)(p 8)(p 9)(original_model _ _ mx)(original_model _ _ mx));[|field comp].
 eapply (ArithmeticFactTransport.transport G _ _ Natural [s 4;s 5]);[exact (eq_reflexivity _ _,(eq0,tt))|field part].
Qed.

Theorem target_at_copy G X K P Q M v (p:nat->term) body lU lV l h r b name x U V s arg T F Vn a c z da av db bv t h0 d
 (ready:derives G(ArithmeticSelectedStampLeaves.ready X))(org:derives G(price X p body lU lV l h r b))
 (signed:derives G(seal X(p 0)(p 1)(p 2)body(p 3)(p 4)(p 5)(p 6)(p 7)(p 8)(p 9)))
 (mk:derives G(ArithmeticOccurrenceCopyDescent.models K))(hit:derives G(ArithmeticOccurrenceVariableAction.num K name Zero))
 (mp:derives G(conditions P))(mm:derives G(conditions M))(ix:derives G(inc(obs X)M))(ip:derives G(inc P M))(iq:derives G(inc Q M))
 (sb:derives G(Le(tier 256 v)(syntax_bound M)))(nb:derives G(Le(tier 256 v)(normal_bound M)))
 (qc:derives G(Le(normal_bound Q)v))(xc:derives G(Le(syntax_bound(obs X))v))
 (inner:derives G(orig X (Succ(p 0))(ctx p)(var name)x(pi U V)s))
 (parent:derives G(outer P(Succ(p 0))(ctx p)(app(var name)x)arg T U V da av db bv t h0 d))
 (child:derives G(kids Q(p 0)(p 1)F Vn a c z da db)):derives G(target M(p 0)(p 1)F(pi a c)(p 8)).
Proof.
 pose (eq0:=sort_code G X K p body lU lV l h r b name x U V s ready org signed mk hit inner).
 pose (ep:=ArithmeticFusedCallerProductTyping.at_children G X P Q M v(Succ(p 0))(ctx p)(p 0)(p 1)(var name)x arg U V T F Vn a c z da av db bv t h0 d s
   (and_left _ _ _ ready)mp mm ix ip iq sb nb qc xc inner parent child).
 unfold target;apply and_intro;[field ep|apply and_intro;[field ep|apply and_intro;[|field ep]]].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ep)))].
 repeat first[split|apply eq_reflexivity|exact tt|unfold unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact eq0]].
Qed.
End ArithmeticFusedCopiedCallerOrigin.
Print Assumptions ArithmeticFusedCopiedCallerOrigin.declaration.
Print Assumptions ArithmeticFusedCopiedCallerOrigin.target_at_copy.
