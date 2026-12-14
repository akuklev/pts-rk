(** Compare the registered caller's components using the induction prefix
    at the grade carried by this physical firing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors ArithmeticOriginalApplicationOccurrences ArithmeticSelectedStampWitness
 ArithmeticSelectedLambdaComparison ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedPathDeclarationNestedLambda ArithmeticFusedRetainedCalleeFormation
 ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticRankedRedexProgram
 ArithmeticDevelopedPhysicalOperandJoint ArithmeticDevelopedRegisteredOperator ArithmeticDevelopedCallerFormation ArithmeticDevelopedCallerReturnFormation
 ArithmeticDevelopedCertifiedShift ArithmeticFusedReturnGradeInduction ArithmeticTypedSourceTransfer ArithmeticFusedCompactVariableOrigin
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedPathDeclarationProductRanks.
Module ArithmeticDevelopedPhysicalCallerGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation call_rule:=ArithmeticRankedRedexProgram.Application. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation op:=ArithmeticDevelopedRegisteredOperator.operator. Local Abbreviation formed:=ArithmeticFusedRetainedCalleeFormation.certified.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation original:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed. Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation booked:=ArithmeticDevelopedCallerFormation.data. Local Abbreviation past:=ArithmeticFusedReturnGradeInduction.prior.
Local Abbreviation nested:=ArithmeticDevelopedCallerReturnFormation.nested. Local Abbreviation resources:=ArithmeticFusedPathDeclarationProductRanks.resources.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.

Lemma strict G X Z R P p q d old s r F D C ca i cb j
 (mm:derives G(conditions(obs X)))(alg:ArithmeticUniformSweepProvenance.rules(clocked R P))
 (call:site G(clocked R P)p q d(call_rule old)s(r 9))(edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))(pi(r 2)C)(r 4)))(formation:derives G(formed(obs X)(s 1)D(r 2)(r 3)C ca i cb j)):
 derives G(And(Le(Succ i)(s 6))(Le i d)).
Proof.
 pose(grades:=and_left _ _ _ (and_right _ _ _ formation)).
 pose(reading:=ArithmeticFusedPathDeclarationNestedLambda.reading G X Z(s 1)D(r 2)(r 3)(r 2)C ca i cb j(r 4)mm(and_left _ _ _ signed)(and_right _ _ _ signed)grades).
 pose(price:=ArithmeticDevelopedPhysicalOperandJoint.at_mark G R P p q d old s r F(ArithmeticSelectedLambdaComparison.source X)(s 1)i j alg call edges children frame reading).
 pose(ret:=ArithmeticUniformSweepBetaSource.returned G p old s d r F frame).
 assert(cut:derives G(Le(Succ(r 14))(s 6)))by field ret.
 apply and_intro;[eapply left_equality;[apply successor,symmetry;exact(and_left _ _ _ price)|exact cut]|exact(and_right _ _ _ price)].
Qed.

Theorem at_frame G X Z R P p q d old s r F D C ca cb S0 K H0 T0 R0 budget v line N
 n E fn x T o k V B E0 L H result
 (M:=dst H0 T0 R0)(mm:derives G(conditions(obs X)))(alg:ArithmeticUniformSweepProvenance.rules(clocked R P))
 (call:site G(clocked R P)p q d(call_rule old)s(r 9))(edges:derives G(ArithmeticUniformSweepProvenance.call_edges q old s r))
 (children:derives G(ArithmeticUniformSweepProvenance.call(clocked R P)p d old s r))(frame:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (signed:derives G(op X Z(s 1)D(lam(r 2)(r 3))(pi(r 2)C)(r 4)))(formation:derives G(formed(obs X)(s 1)D(r 2)(r 3)C ca(o 3)cb(o 5)))
 (res:resources G S0 K M H0 T0 R0 budget v line)(included:derives G(inc(obs X)M))(later:derives G(inc M N))
 (source:derives G(original X n E fn x T o))(small:derives G(typed S0 n E(app fn x)T))
 (gap:derives G(link k V(pi(o 0)(o 1))))(physical:derives G(Eq V(pi(r 2)C)))(product:derives G(Eq C(pi B E0)))
 (receipt:derives G(booked(obs X)n E x(o 1)(o 6)(o 7)T(o 5)L H))(ih:derives G(past M N(s 6)))
 (go:nested G(obs X)M n E(o 0)k B E0(o 1)L H(o 5)result):derives G result.
Proof.
 pose(bound:=strict G X Z R P p q d old s r F D C ca(o 3)cb(o 5)mm alg call edges children frame signed formation).
 pose(ready:=ArithmeticFusedPathDeclarationProductRanks.ready res).
 pose(shape:=transitivity _ _ _ _ physical(ArithmeticBinaryConstructors.binary_equal G TPi(r 2)C(r 2)(pi B E0)(eq_reflexivity _ _)product)).
 exact(ArithmeticDevelopedCallerReturnFormation.at_source_product G X S0 M N v n E fn x T o k V(r 2)B E0 L H(s 6)result
 (and_left _ _ _ ready)included(ArithmeticFusedPathDeclarationProductRanks.normal res)later
 (ArithmeticFusedPathDeclarationProductRanks.qsize res)(ArithmeticFusedPathDeclarationProductRanks.paid res)
 source small gap shape receipt ih(and_left _ _ _ bound)go).
Qed.
End ArithmeticDevelopedPhysicalCallerGrades.
Print Assumptions ArithmeticDevelopedPhysicalCallerGrades.at_frame.
