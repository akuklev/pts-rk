(** At a selected-body beta, the argument's recursive classifier read
    pays at the returned mark even when its source type is neutral. *)
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticTreeCodes ArithmeticSelectedStampWitness ArithmeticRankedLookupInterfaces
 ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedEndpointPriceQuery ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedOccurrenceCopyPolicy ArithmeticFusedOccurrenceCopySweep ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticDevelopedSelectedReturnTyping ArithmeticDevelopedSelectedOperandIdentity ArithmeticUniformContractumSupply ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry
 ArithmeticHereditaryNormalSetup ArithmeticFusedOccurrenceCopyHead ArithmeticTypedEnvironmentSyntax ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticFusedOccurrenceCopyInterface ArithmeticUniformRankedNodes ArithmeticCapturedBinderRows.
Module ArithmeticDevelopedEndpointPriceBeta.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation price:=ArithmeticDevelopedEndpointPriceQuery.query. Local Abbreviation pair:=ArithmeticTreeCodes.pair_term.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Ltac part h := ea_project h.
Theorem at_selected G X E p d old s r R Pol fn x C o
 F Copy label flag Aout Bout K0 D0 z A B returned U ca0 ai cb0 bi rx h1 y1 h2 K k D u raw script L H Y ca i cb j (n:=s 1)(Q:=obs X)
 (caller:derives G(orig X(Succ n)E fn x C o))(actual:derives G(row K n k u(o 0)raw script A))
 (endpoint:derives G(Eq U(pi L H)))(after:derives G(grades Y n D L H ca i cb j))
 (kids:derives G(call(clocked R Pol)p d old s r))(fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (check:derives G(ArithmeticHereditaryNormalSetup.conditions K0))(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy label flag))
 (body:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true(r 3))))(fired:derives G(Eq(r 9)(lam Aout Bout)))
 (lower:derives G(ArithmeticCapturedLowerEntry.row K0(ArithmeticCapturedLiteralEntry.slots n D0 z A B returned U ca0 ai cb0 bi)(r 3)rx h1 y1 h2))
 (child:derives G(price Q K Y E D p n k u(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(rd(pars p)n(r 9)label i j).
Proof.
 pose(id0:=ArithmeticDevelopedSelectedReturnTyping.at_firing G p s r d old F Copy label flag Aout Bout K0 n D0 z A B returned U ca0 ai cb0 bi rx h1 y1 h2 check fr cp body fired lower).
 pose(term_id:=and_left _ _ _ id0);pose(mark_id:=and_left _ _ _ (and_right _ _ _ id0)).
 pose(cost:=transitivity _ _ _ _ (symmetry _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ id0))))endpoint).
 assert(real:derives G(row K n k u(o 0)raw script(pi L H)))by(apply and_intro;[exact(and_left _ _ _ actual)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ actual)];repeat first[split|apply eq_reflexivity|exact cost|exact tt]]).
 assert(form:derives G(grades Q(Succ n)E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by(pose(h:=and_left _ _ _ caller);part h).
 pose(answer:=ArithmeticDevelopedEndpointPriceQuery.use G Q K Y E D p n k u(o 0)(s 3)(s 5)(pair(r 6)(r 7))(o 2)raw script(pi L H)child(and_left _ _ _ (and_left _ _ _ form))real).
 pose(guard:=and_right _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs G _ p d old s r kids)).
 pose(read:=ArithmeticDevelopedSweepPriceQuery.use G Y n D p n(pi L H)(s 3)(s 5)(r 6)(r 7)L H ca i cb j Aout Bout answer(transitivity _ _ _ _ (symmetry _ _ _ term_id)fired)(eq_reflexivity G _)after guard).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point G(pars p)n(r 6)(r 7)(r 9)label i j term_id mark_id read).
Qed.
Theorem at_beta G X E p d old s r R Pol fn x C o
 F Copy label flag Aout Bout K0 D0 z A B returned U ca0 ai cb0 bi rx h1 y1 h2 K k D u raw script L H Y ca i cb j (n:=s 1)(Q:=obs X)
 (caller:derives G(orig X(Succ n)E fn x C o))(actual:derives G(row K n k u(o 0)raw script A))
 (endpoint:derives G(Eq U(pi L H)))(after:derives G(grades Y n D L H ca i cb j))
 (kids:derives G(call(clocked R Pol)p d old s r))(fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F)
 (check:derives G(ArithmeticHereditaryNormalSetup.conditions K0))(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy label flag))
 (body:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true(r 3))))(fired:derives G(Eq(r 9)(lam Aout Bout)))
 (lower:derives G(ArithmeticCapturedLowerEntry.row K0(ArithmeticCapturedLiteralEntry.slots n D0 z A B returned U ca0 ai cb0 bi)(r 3)rx h1 y1 h2))
 (ty0:derives G(ty K0 n D0 returned U))(child:derives G(price Q K Y E D p n k u(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(rd(pars p)n(r 9)label i j).
Proof.
 exact(at_selected G X E p d old s r R Pol fn x C o F Copy label flag Aout Bout K0 D0 z A B returned U ca0 ai cb0 bi rx h1 y1 h2 K k D u raw script L H Y ca i cb j caller actual endpoint after kids fr check cp body fired lower child).
Qed.
End ArithmeticDevelopedEndpointPriceBeta.
Print Assumptions ArithmeticDevelopedEndpointPriceBeta.at_beta.
Print Assumptions ArithmeticDevelopedEndpointPriceBeta.at_selected.
