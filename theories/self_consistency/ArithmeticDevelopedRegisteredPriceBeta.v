(** Instantiate the two recursive prices using the children of the same
    marked beta. The operator is queried at its original product. A
    product-valued argument can be queried at the independently read
    endpoint even if the original argument is itself an application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTreeCodes ArithmeticCallSyntax
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness
 ArithmeticDevelopedSweepPriceQuery ArithmeticDevelopedRegisteredCallerGrades ArithmeticDevelopedRegisteredLeafClock
 ArithmeticOriginalApplicationOccurrences ArithmeticRankedLookupInterfaces ArithmeticTypedSourceTransfer ArithmeticFusedPathDeclarationProductRanks
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOperandStamp ArithmeticFusedOperandScene ArithmeticTypingRowDescent
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticCapturedBinderRows ArithmeticFusedOccurrenceCopyPolicy ArithmeticUniformSweepProvenance
 ArithmeticFusedOccurrenceCopySweep ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyInterfaceUse
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticRankedRedexProgram ArithmeticFusedPathDeclarationRecoveredProduct
 ArithmeticHereditaryNormalSyntax ArithmeticDevelopedDeclaredComponentGrades ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply
 ArithmeticDevelopedSelectedOperandIdentity ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedOccurrenceCopyHead ArithmeticOrderDeductions.
Module ArithmeticDevelopedRegisteredPriceBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation pair:=ArithmeticTreeCodes.pair_term. Local Abbreviation query:=ArithmeticDevelopedSweepPriceQuery.query.
Local Abbreviation prices:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation rd:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation stamp:=ArithmeticFusedOperandStamp.row. Local Abbreviation ord:=ArithmeticTypingRowDescent.carrier.
Local Abbreviation scene:=ArithmeticFusedOperandScene.scene. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation live:=ArithmeticFusedPathDeclarationApplicationSource.observed. Local Abbreviation product:=ArithmeticFusedPathDeclarationRecoveredProduct.is_product.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation srt:= (unary TSort).
Local Ltac part h := ea_project h.
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|assumption|exact tt].
Lemma at_operator G X E p d old s r R Pol fn x C o
 K F ST SR budget v ctrl tick k D u raw script L H Y ca i cb j (n:=s 1)(Q:=obs X)(M:=dst F ST SR)
 (res:sup G Q K M F ST SR budget v ctrl)(paid:derives G(stamp Q K M F v ctrl tick))(fit:derives G(Le tick(ord Q)))
 (place:derives G(scene Q F v ctrl n k E D u))(caller:derives G(orig X(Succ n)E fn x C o))(parent:derives G(live Q Q tick(Succ n)E(app fn x)C))
 (actual:derives G(row K n k u(pi(o 0)(o 1))raw script(pi L H)))(my:derives G(ArithmeticTypedSourceTransfer.models Y))(after:derives G(prices Y n D L H ca i cb j))
 (kids:derives G(call(clocked R Pol)p d old s r))
 (child:derives G(query Q(Succ n)E p n(pi(o 0)(o 1))(s 2)(s 4)(pair(lam(r 2)(r 3))(r 4)))):
 derives G(rd(pars p)n(lam(r 2)(r 3))(r 4)i j).
Proof.
 pose(ids:=ArithmeticDevelopedRegisteredCallerGrades.at_parent G X K F ST SR budget v ctrl tick n k E D u fn x C o raw script L H Y ca i cb j res paid fit place caller parent actual my after).
 pose(ei:=and_left _ _ _ ids);pose(ej:=and_right _ _ _ ids).
 assert(src:derives G(prices Q(Succ n)E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by(pose(h:=and_left _ _ _ caller);part h).
 assert(cost:derives G(prices Q(Succ n)E(o 0)(o 1)(o 2)i(o 4)j)).
 { apply and_intro;apply and_intro.
   - exact(and_left _ _ _ (and_left _ _ _ src)).
   - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_left _ _ _ src))];eqs.
   - exact(and_left _ _ _ (and_right _ _ _ src)).
   - eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ (and_right _ _ _ src))];eqs. }
 pose(phys:=ArithmeticFusedOccurrenceCopySweep.inputs G _ p d old s r kids).
 exact(ArithmeticDevelopedSweepPriceQuery.use G Q(Succ n)E p n(pi(o 0)(o 1))(s 2)(s 4)(lam(r 2)(r 3))(r 4)(o 0)(o 1)(o 2)i(o 4)j(r 2)(r 3)
  child(eq_reflexivity G _)(eq_reflexivity G _)cost(and_left _ _ _ phys)).
Qed.
Lemma at_argument G X E p d old s r R Pol fn x C o
 K F ST SR budget v ctrl k D u raw script L H Y ca i cb j ann body (n:=s 1)(Q:=obs X)(M:=dst F ST SR)
 (res:sup G Q K M F ST SR budget v ctrl)(paid:derives G(stamp Q K M F v ctrl(ord Q)))
 (place:derives G(scene Q F v ctrl n k E D u))(caller:derives G(orig X(Succ n)E fn x C o))(isprod:derives G(product(o 0)))
 (actual:derives G(row K n k u(o 0)raw script(pi L H)))(my:derives G(ArithmeticTypedSourceTransfer.models Y))(after:derives G(prices Y n D L H ca i cb j))
 (kids:derives G(call(clocked R Pol)p d old s r))(head:derives G(Eq(r 6)(lam ann body)))
 (child:derives G(query Q(Succ n)E p n(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):derives G(rd(pars p)n(r 6)(r 7)i j).
Proof.
 pose(hd:=and_left _ _ _ caller).
 assert(form:derives G(prices Q(Succ n)E(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)))by part hd.
 pose(ty0:=and_left _ _ _ (and_left _ _ _ form)).
 assert(operand:derives G(ty Q(Succ n)E x(o 0)))by part hd.
 pose(ck:=and_left _ _ _ (ArithmeticFusedPathDeclarationProductRanks.ready res)).
 pose(original:=and_intro _ _ _ ty0(ArithmeticTypingRowDescent.from_typing G Q(Succ n)E(o 0)(srt(o 2))ck ty0)).
 pose(nf:=ArithmeticDevelopedDeclaredComponentGrades.normal_type _ _ _ _ _ _ _ _ _ _ _ _ _ _ res operand).
 pose(keep:=and_right _ _ _ (ArithmeticFusedOccurrenceCopySweep.inputs G _ p d old s r kids)).
 eapply(ArithmeticDevelopedRegisteredLeafClock.at_product G X K F ST SR budget v ctrl(ord Q)n k E D u(o 0)(o 2)raw script L H Y ca i cb j _
  res paid(ArithmeticOrderDeductions.reflexive _ _)place original nf isprod actual my after).
 intros J f A B a b ext eq price;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose proof(ext _ child)as row0;rewrite ArithmeticDevelopedSweepPriceQuery.query_ren,ArithmeticCallSyntax.pair_rename in row0.
 pose proof(ext _ head)as hd0;cbn[rename_formula]in hd0;rewrite ArithmeticBinaryConstructors.binary_rename in hd0.
 pose proof(ext _ keep)as guard;rewrite ArithmeticFusedOccurrenceCopySweepCode.keeps_ren in guard.
 exact(ArithmeticDevelopedSweepPriceQuery.use J(obs(rx f X))(Succ(rn f n))(rn f E)(rr f p)(rn f n)(rn f(o 0))(rn f(s 3))(rn f(s 5))
  (rn f(r 6))(rn f(r 7))A B a(rn f i)b(rn f j)(rn f ann)(rn f body)row0 hd0 eq price guard).
Qed.
Theorem at_beta G X E p d old s r R Pol fn x C o
 F0 Copy label flag Aout Bout K0 D0 z A B returned U ca0 ai cb0 bi rx0 h1 y1 h2
 K F ST SR budget v ctrl k D u raw script L H Y ca i cb j (n:=s 1)(Q:=obs X)(M:=dst F ST SR)
 (res:sup G Q K M F ST SR budget v ctrl)(paid:derives G(stamp Q K M F v ctrl(ord Q)))
 (place:derives G(scene Q F v ctrl n k E D u))(caller:derives G(orig X(Succ n)E fn x C o))(isprod:derives G(product(o 0)))
 (actual:derives G(row K n k u(o 0)raw script A))(endpoint:derives G(Eq U(pi L H)))
 (my:derives G(ArithmeticTypedSourceTransfer.models Y))(after:derives G(prices Y n D L H ca i cb j))
 (kids:derives G(call(clocked R Pol)p d old s r))(fr:ArithmeticUniformSweepBetaSource.frame G p old s d r F0)
 (check:derives G(ArithmeticHereditaryNormalSetup.conditions K0))(cp:derives G(ArithmeticUniformContractumSupply.certified(ArithmeticUniformSweepBetaSource.worker p s r d)Copy label flag))
 (body:derives G(Not(ArithmeticFusedOccurrenceCopyHead.shape true(r 3))))(fired:derives G(Eq(r 9)(lam Aout Bout)))
 (lower:derives G(ArithmeticCapturedLowerEntry.row K0(ArithmeticCapturedLiteralEntry.slots n D0 z A B returned U ca0 ai cb0 bi)(r 3)rx0 h1 y1 h2))
 (ty0:derives G(ty K0 n D0 returned U))(child:derives G(query Q(Succ n)E p n(o 0)(s 3)(s 5)(pair(r 6)(r 7)))):
 derives G(rd(pars p)n(r 9)label i j).
Proof.
 pose(id0:=ArithmeticDevelopedSelectedOperandIdentity.at_firing G p s r d old F0 Copy label flag Aout Bout K0 n D0 z A B returned U ca0 ai cb0 bi rx0 h1 y1 h2 check fr cp body fired lower ty0).
 pose(term_id:=and_left _ _ _ id0);pose(mark_id:=and_left _ _ _ (and_right _ _ _ id0)).
 pose(cost:=transitivity _ _ _ _ (symmetry _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ id0))))endpoint).
 assert(run:derives G(row K n k u(o 0)raw script(pi L H)))by(apply and_intro;[exact(and_left _ _ _ actual)|eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ actual)];eqs]).
 pose(arg:=at_argument G X E p d old s r R Pol fn x C o K F ST SR budget v ctrl k D u raw script L H Y ca i cb j Aout Bout res paid place caller isprod run my after kids
 (transitivity _ _ _ _ (symmetry _ _ _ term_id)fired)child).
 exact(ArithmeticFusedOccurrenceCopyInterfaceUse.point G(pars p)n(r 6)(r 7)(r 9)label i j term_id mark_id arg).
Qed.
End ArithmeticDevelopedRegisteredPriceBeta.
Print Assumptions ArithmeticDevelopedRegisteredPriceBeta.at_operator.
Print Assumptions ArithmeticDevelopedRegisteredPriceBeta.at_argument.
Print Assumptions ArithmeticDevelopedRegisteredPriceBeta.at_beta.
