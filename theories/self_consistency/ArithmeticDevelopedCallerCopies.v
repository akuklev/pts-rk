(** Use the actual caller's argument copy and original product read to
    construct the dependent substitution square in its real binder depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup
 ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedIndexedPosition ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier
 ArithmeticDevelopedCallerFormation ArithmeticFusedSelectedResultSource ArithmeticFusedPathDeclarationSquareRows ArithmeticOriginalApplicationOccurrences
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceChecks ArithmeticDevelopedFiringAfterOffsets ArithmeticDevelopedFiringDecrease ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticRankStampNodes ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses.
Module ArithmeticDevelopedCallerCopies.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation anchor:=ArithmeticFusedSelectedIndexedPosition.anchor. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation big:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation raw:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation form:=ArithmeticDevelopedCallerFormation.data. Local Abbreviation offer:=ArithmeticFusedSelectedResultSource.scoped_offer.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Ltac eqs:=repeat first[split|apply eq_reflexivity|exact tt|assumption].
Definition depth G X P w N E b c n y (root:derives G(Eq(w 0)(Succ(w 3))))(loc:derives G(anchor X P w N E b c n y)):derives G(Eq N(Succ n)).
Proof.
 pose(state:=and_right _ _ _ loc).
 eapply transitivity;[exact(and_left _ _ _ state)|];eapply transitivity;[exact(addition_left G _ _ b root)|].
 eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,symmetry;exact(and_left _ _ _ (and_right _ _ _ state))].
Qed.
Definition replacement G X P w N E b c n y f x C o (budget:derives G(fund X P w))(loc:derives G(anchor X P w N E b c n y))
 (app0:derives G(orig X N E f x C o)):sc G n y.
Proof.
 pose(state:=and_right _ _ _ loc);pose(cfg:=and_left _ _ _ budget).
 assert(amt:derives G(Le b(base P))).
 { eapply transitive;[|exact(and_left _ _ _ (and_right _ _ _ budget))].
   eapply transitive;[|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ app0))))].
   eapply right_equality;[apply symmetry;exact(and_left _ _ _ state)|apply ArithmeticDigitBounds.extend_left]. }
 pose(val:=ArithmeticOffsetSubstitutionCarrier.offset_scope G P(w 3)Zero b(w 5)y cfg amt(zero _ _)(and_right _ _ _ (and_right _ _ _ budget))
 (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ state)))).
 exists(big P),(raw P);split;[exact(ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ cfg)|].
 pose(eq:=symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ state))).
 eapply ArithmeticFactTransport.transport;[|exact val];eqs.
Defined.
Theorem prepared_source G X P w N E b c n u f x C o L H ar br result
 (check:derives G(conditions(obs X)))(machine:derives G(cm(box w)))(budget:derives G(fund X P w))(loc:derives G(anchor X P w N E b c n u))
 (root:derives G(Eq(w 0)(Succ(w 3))))(price:derives G(Le(Succ c)N))(app0:derives G(orig X N E f x C o))
 (copied:derives G(cp(box w)c u(w 6)x(o 12)ar br))(classifier:derives G(form(obs X)N E x(o 1)(o 6)(o 7)C(o 5)L H))
 (go:ArithmeticFusedSelectedResultSource.prepared_offer G n c u(o 1)L H ar(o 7)result):derives G result.
Proof.
 pose(Q:=obs X);pose(eq:=depth G X P w N E b c n u root loc);pose(es:=successor _ _ _ eq).
 pose(parts:=and_left _ _ _ (and_right _ _ _ app0)).
 assert(arg:derives G(ty Q N E x(o 0)))by(field parts).
 assert(cod:derives G(ty Q(Succ N)(xt E(o 0))(o 1)(srt(o 4))))by(field parts).
 pose(run:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ classifier))).
 eapply(ArithmeticFusedSelectedResultSource.prepared_fields G Q n E c u x(o 0)(o 1)(o 4)(o 6)(o 7)L H ar result check).
 - eapply ArithmeticFactTransport.transport;[|exact arg];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact cod];eqs.
 - apply ArithmeticDiscreteOrder.reflects;eapply right_equality;[exact eq|exact price].
 - exact(replacement G X P w N E b c n u f x C o budget loc app0).
 - exists(w 8),(w 9);split;[exact(and_left _ _ _ machine)|exact(and_left _ _ _ copied)].
 - exists(syntax_bound Q),(syntax_table Q);split;[exact(original_model _ _ check)|exact(and_left _ _ _ (and_right _ _ _ classifier))].
 - eapply ArithmeticFactTransport.transport;[|exact run];eqs.
 - exact go.
Qed.
Theorem at_source G X P w N E b c n u f x C o L H ar br result
 (check:derives G(conditions(obs X)))(machine:derives G(cm(box w)))(budget:derives G(fund X P w))(loc:derives G(anchor X P w N E b c n u))
 (root:derives G(Eq(w 0)(Succ(w 3))))(price:derives G(Le(Succ c)N))(app0:derives G(orig X N E f x C o))
 (copied:derives G(cp(box w)c u(w 6)x(o 12)ar br))(classifier:derives G(form(obs X)N E x(o 1)(o 6)(o 7)C(o 5)L H))
 (go:offer G n c u(o 1)L H ar(o 7)result):derives G result.
Proof.
 eapply(prepared_source G X P w N E b c n u f x C o L H ar br result check machine budget loc root price app0 copied classifier).
 intros K g ur br0 m shift body J h v l b0 total A B0 C0 W R R0 H0 S j more sh le ri ab ch fee run supply _.
 exact(go K g ur br0 m shift body J h v l b0 total A B0 C0 W R R0 H0 S j more sh le ri ab ch fee run supply).
Qed.
Local Abbreviation rn:=rename_term. Local Abbreviation rnX:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation receipt:=ArithmeticDevelopedCallerFormation.result. Local Abbreviation operand:=ArithmeticDevelopedFiringAfterOffsets.operand.
Local Abbreviation grant:=ArithmeticDevelopedSourcePolicy.facts.
Definition consume G X (s:nat->term) x C (o:nat->term) ar target:=forall J f L H,mv G J f->
 derives J(form(obs(rnX f X))(rn f(s 0))(rn f(s 1))(rn f x)(rn f(o 1))(rn f(o 6))(rn f(o 7))(rn f C)(rn f(o 5))L H)->
 offer J(rn f(s 4))(rn f(s 3))(rn f(s 5))(rn f(o 1))L H(rn f ar)(rn f(o 7))(rename_formula f target).
Definition prepared G X (s:nat->term) x C (o:nat->term) ar target:=forall J f L H,mv G J f->
 derives J(form(obs(rnX f X))(rn f(s 0))(rn f(s 1))(rn f x)(rn f(o 1))(rn f(o 6))(rn f(o 7))(rn f C)(rn f(o 5))L H)->
 ArithmeticFusedSelectedResultSource.prepared_offer J(rn f(s 4))(rn f(s 3))(rn f(s 5))(rn f(o 1))L H(rn f ar)(rn f(o 7))(rename_formula f target).
Theorem prepared_result G X Z P w Q U D V T oh th (s:nat->term) fn x C o ar br target
 (allow:derives G(grant X Z P w Q U D V T oh th))(root:derives G(ArithmeticDevelopedSourcePolicy.depth w))
 (loc:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(price:derives G(Le(Succ(s 3))(s 0)))
 (app0:derives G(orig X(s 0)(s 1)fn x C o))(copy:derives G(operand X Z w s x(o 0)(o 12)ar br))
 (formed:derives G(receipt(obs X)(s 0)(s 1)x(o 1)(o 6)(o 7)C(o 5)))(go:prepared G X s x C o ar target):derives G target.
Proof.
 eapply(ArithmeticDevelopedCallerFormation.open_result G(obs X)(s 0)(s 1)x(o 1)(o 6)(o 7)C(o 5)target formed).
 intros J f L H ext classifier.
 pose proof(ext _ allow)as paid;rewrite ArithmeticDevelopedFiringDecrease.facts_ren in paid.
 pose proof(ext _ copy)as copied;rewrite ArithmeticDevelopedFiringAfterOffsets.operand_ren in copied.
 pose(models:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ paid)))).
 eapply(prepared_source J(rnX f X)(rp f P)(rr f w)(rn f(s 0))(rn f(s 1))(rn f(s 2))(rn f(s 3))(rn f(s 4))(rn f(s 5))(rn f fn)(rn f x)(rn f C)(rr f o)L H(rn f ar)(rn f br)(rename_formula f target));
 [field paid|exact(and_right _ _ _ (and_right _ _ _ models))|field paid|lift ext loc ArithmeticFusedSelectedIndexedPosition.anchor_ren|exact(ext _ root)|exact(ext _ price)|
 lift ext app0 ArithmeticOriginalApplicationOccurrences.origin_ren|exact(and_right _ _ _ copied)|exact classifier|exact(go J f L H ext classifier)].
Qed.
Theorem at_result G X Z P w Q U D V T oh th (s:nat->term) fn x C o ar br target
 (allow:derives G(grant X Z P w Q U D V T oh th))(root:derives G(ArithmeticDevelopedSourcePolicy.depth w))
 (loc:derives G(anchor X P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)))(price:derives G(Le(Succ(s 3))(s 0)))
 (app0:derives G(orig X(s 0)(s 1)fn x C o))(copy:derives G(operand X Z w s x(o 0)(o 12)ar br))
 (formed:derives G(receipt(obs X)(s 0)(s 1)x(o 1)(o 6)(o 7)C(o 5)))(go:consume G X s x C o ar target):derives G target.
Proof.
 eapply(prepared_result G X Z P w Q U D V T oh th s fn x C o ar br target allow root loc price app0 copy formed).
 intros J f L H move data K g ur br0 m shift body E h v l b total A B0 C0 W R N H0 S j more sh le ri ab ch fee run supply _.
 exact(go J f L H move data K g ur br0 m shift body E h v l b total A B0 C0 W R N H0 S j more sh le ri ab ch fee run supply).
Qed.
End ArithmeticDevelopedCallerCopies.
Print Assumptions ArithmeticDevelopedCallerCopies.at_source.
Print Assumptions ArithmeticDevelopedCallerCopies.at_result.
Print Assumptions ArithmeticDevelopedCallerCopies.prepared_result.
