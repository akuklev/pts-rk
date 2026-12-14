(** Transport the original caller's product read through the substitution at
    the registered call. Use the callee's recovered codomain and the operand
    copied by that same call as the two inputs of the resulting raw beta. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceProductTyping
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticScopeCarrier ArithmeticTypedModelSyntax ArithmeticFusedZeroSelection ArithmeticNeutralScopeInputs ArithmeticProjectedRawInput
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticFusedSelectedResultProduct ArithmeticCapturedBinderRows
 ArithmeticCapturedBetaEndpoint ArithmeticArgumentPruning ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDevelopedRestoredRead ArithmeticDevelopedCallerFormation ArithmeticDevelopedRootOperand ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource ArithmeticOriginalApplicationOccurrences
 ArithmeticOccurrenceCopyDescent ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticScopedRenaming ArithmeticClauseRenaming.
Module ArithmeticDevelopedRootProductSquare.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift EAProofTactics.ProjectField.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation raw M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation pi:=(binary TPi).
Local Abbreviation room:=ArithmeticScopeCarrier.scope_limit. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation output:=ArithmeticFusedSelectedResultProduct.prepared_output. Local Abbreviation recovery:=ArithmeticDevelopedRestoredRead.recovery.
Local Abbreviation form0:=ArithmeticDevelopedCallerFormation.data. Local Abbreviation obs:=ArithmeticSelectedStampWitness.obs. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.

Lemma components G n u k V U C ann B Z (restore:recovery G n u k V U C)(shape:derives G(Eq V(pi ann B)))
 (go:forall J f M ur da db,mv G J f->derives J(conditions M)->derives J(raw M Shift[Zero;rn f u;ur])->
 derives J(row M(rn f n)(rn f k)(rn f u)(rn f U)(rn f ann)da(rn f ann))->
 derives J(row M(Succ(rn f n))(Succ(rn f k))ur(rn f C)(rn f B)db(rn f B))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(id0:=fun i:nat=>i);assert(ext:mv G G id0)by(intros Y h;unfold id0;rewrite ArithmeticScopedRenaming.identity;exact h).
 eapply(restore G id0 ann B Z ext);[unfold id0;rewrite ArithmeticClauseRenaming.term_identity;exact shape|].
 intros J f M more model;unfold id0;rewrite !ArithmeticClauseRenaming.term_identity.
 intros K g ur da db next sh d c;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in sh;repeat rewrite rename_term_comp in d;repeat rewrite rename_term_comp in c.
 exact(go K _ (rename_parameters g M)ur da db(join _ _ _ _ _ more next)ltac:(lift next model conditions_rename)sh d c).
Qed.

Lemma output_up G n k u L H arg B h Z J f (more:mv G J f)(go:output G n k u L H arg B h Z):
 output J(rn f n)(rn f k)(rn f u)(rn f L)(rn f H)(rn f arg)(rn f B)(rn f h)(rename_formula f Z).
Proof.
 intros K g v l b t X A C D R N T S j m sh left right sub ch fee run scopes end0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 repeat rewrite rename_term_comp in *.
 exact(go K _ v l b t X A C D R N T S j(join _ _ _ _ _ more m)sh left right sub ch fee run scopes end0).
Qed.

Lemma with_scopes G P Z (cfg:derives G(conditions P))
 (go:forall J f,mv G J f->(forall n D x U,derives G(ty P n D x U)->sc J(rn f n)(rn f x))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(W:=ArithmeticFusedZeroSelection.sum[syntax_bound P;room(normal_bound P)]).
 eapply(ArithmeticSourceModelWitnesses.with_model G W Z);intros J f R N T A more _ _ _ _ mq.
 pose(Q:=ArithmeticTypedModelSyntax.instance(rn f W)R N T A);pose(P1:=rename_parameters f P).
 assert(space:derives J(And(Le(syntax_bound P1)(syntax_bound Q))(Le(room(normal_bound P1))(syntax_bound Q)))).
 { apply and_intro;eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover| |apply ArithmeticTypedModelSyntax.syntax_cover].
 - apply(more(Le(syntax_bound P)W));unfold W;ArithmeticFusedZeroSelection.pick.
 - change(derives J(Le(room(rn f(normal_bound P)))(rn f W)));rewrite <-ArithmeticScopeCarrier.scope_limit_rename;apply(more(Le(room(normal_bound P))W));unfold W;ArithmeticFusedZeroSelection.pick. }
 apply(go J f more);intros n D x U typed.
 exact(ArithmeticNeutralScopeInputs.typed_scope J P1 Q _ _ _ _ ltac:(lift more cfg conditions_rename)mq space ltac:(lift more typed ArithmeticTypedEnvironmentSyntax.typing_rename)).
Qed.

Theorem at_rows G P n k u a C t h L H arg B ur D V E U cb Z
 (cfg:derives G(conditions P))(cut:derives G(Le k n))(replace:derives G(ty P n D u V))
 (operand:derives G(ty P(Succ n)E a U))(cod:derives G(ty P(Succ(Succ n))(binary GExtend E U)C(unary TSort cb)))
 (first:derives G(raw P Substitute[Zero;a;C;t]))(paid:derives G(read P(Succ n)t h(pi L H)))
 (shift:wit G Shift[Zero;u;ur])(actual:wit G Substitute[k;u;a;arg])(body:wit G Substitute[Succ k;ur;C;B])
 (go:output G n k u L H arg B h Z):derives G Z.
Proof.
 assert(original:wit G Substitute[Zero;a;C;t])by(exists(syntax_bound P),(syntax_table P);split;[exact(original_model _ _ cfg)|exact first]).
 eapply(with_scopes G P Z cfg);intros J f more take.
 pose proof(more _ paid)as r;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in r.
 exact(ArithmeticFusedSelectedResultProduct.prepared_copies J(rename_parameters f P)(rn f n)(rn f k)(rn f u)(rn f a)(rn f C)(rn f t)
 (rn f ur)(rn f arg)(rn f B)(rn f h)(rn f L)(rn f H)(rename_formula f Z)ltac:(lift more cfg conditions_rename)(more _ cut)
 (take _ _ _ _ replace)(take _ _ _ _ operand)(take _ _ _ _ cod)r(wm _ _ _ _ _ more original)(wm _ _ _ _ _ more shift)
 (wm _ _ _ _ _ more actual)(wm _ _ _ _ _ more body)(output_up _ _ _ _ _ _ _ _ _ _ J f more go)).
Qed.
Definition formed G P N E a C t h T j n k u arg B Z:=forall J f L H,mv G J f->
 derives J(form0(rename_parameters f P)(rn f N)(rn f E)(rn f a)(rn f C)(rn f t)(rn f h)(rn f T)(rn f j)L H)->
 output J(rn f n)(rn f k)(rn f u)L H(rn f arg)(rn f B)(rn f h)(rename_formula f Z).
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation result0:=ArithmeticDevelopedCallerFormation.result.
Local Abbreviation rx:=ArithmeticSelectedStampWitness.ren. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Theorem at_copies G X N E fn a T o n k u arg B ur D V Z
 (cfg:derives G(conditions(obs X)))(cut:derives G(Le k n))(depth:derives G(Eq N(Succ n)))(replace:derives G(ty(obs X)n D u V))
 (prior:derives G(orig X N E fn a T o))(demand:derives G(result0(obs X)N E a(o 1)(o 6)(o 7)T(o 5)))
 (shift:wit G Shift[Zero;u;ur])(actual:wit G Substitute[k;u;a;arg])(body:wit G Substitute[Succ k;ur;o 1;B])
 (go:formed G(obs X)N E a(o 1)(o 6)(o 7)T(o 5)n k u arg B Z):derives G Z.
Proof.
 pose(P:=obs X);pose(parts:=and_left _ _ _ (and_right _ _ _ prior)).
 assert(ta:derives G(ty P(Succ n)E a(o 0))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ parts))];repeat first[split|apply eq_reflexivity|exact depth|exact tt]. }
 assert(tb:derives G(ty P(Succ(Succ n))(binary GExtend E(o 0))(o 1)(unary TSort(o 4)))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts))))];
   repeat first[split|apply eq_reflexivity|apply successor;exact depth|exact tt]. }
 eapply(ArithmeticDevelopedCallerFormation.open_result G P N E a(o 1)(o 6)(o 7)T(o 5)Z demand).
 intros J f L H more form. pose(Q:=rename_parameters f P).
 assert(rd:derives J(read Q(Succ(rn f n))(rn f(o 6))(rn f(o 7))(pi L H))).
 { eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ form)))];repeat first[split|apply eq_reflexivity|exact(more _ depth)|exact tt]. }
 pose proof(more _ tb)as cod;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in cod.
 eapply(at_rows J Q(rn f n)(rn f k)(rn f u)(rn f a)(rn f(o 1))(rn f(o 6))(rn f(o 7))L H(rn f arg)(rn f B)(rn f ur)
 (rn f D)(rn f V)(rn f E)(rn f(o 0))(rn f(o 4))(rename_formula f Z)).
 - lift more cfg conditions_rename.
 - exact(more _ cut).
 - lift more replace ArithmeticTypedEnvironmentSyntax.typing_rename.
 - lift more ta ArithmeticTypedEnvironmentSyntax.typing_rename.
 - exact cod.
 - exact(and_left _ _ _ (and_right _ _ _ form)).
 - exact rd.
 - exact(wm _ _ _ _ _ more shift).
 - exact(wm _ _ _ _ _ more actual).
 - exact(wm _ _ _ _ _ more body).
 - exact(go J f L H more form).
Qed.

Theorem at_firing G X w N E fn a T o D V ann B arg mark Z
 (cfg:derives G(conditions(obs X)))(cut:derives G(Le(w 4)(w 3)))(depth:derives G(Eq N(Succ(w 3))))(replace:derives G(ty(obs X)(w 3)D(w 5)V))
 (prior:derives G(orig X N E fn a T o))(demand:derives G(result0(obs X)N E a(o 1)(o 6)(o 7)T(o 5)))
 (machine:derives G(ArithmeticOccurrenceCopyDescent.models(box w)))(operand:derives G(ArithmeticDevelopedRootOperand.input X w E a(o 0)(o 12)arg mark))
 (restore:recovery G(w 3)(w 5)(w 4)V(o 0)(o 1))(classifier:derives G(Eq V(pi ann B)))
 (go:formed G(obs X)N E a(o 1)(o 6)(o 7)T(o 5)(w 3)(w 4)(w 5)arg B Z):derives G Z.
Proof.
 assert(actual:wit G Substitute[w 4;w 5;a;arg])by(exists(box w 0),(box w 1);split;[exact(and_left _ _ _ machine)|exact(and_left _ _ _ (and_right _ _ _ operand))]).
 eapply(components G(w 3)(w 5)(w 4)V(o 0)(o 1)ann B Z restore classifier).
 intros J f M ur da db more mm shift dom cod.
 pose(P:=obs(rx f X)).
 eapply(at_copies J(rx f X)(rn f N)(rn f E)(rn f fn)(rn f a)(rn f T)(rr f o)(rn f(w 3))(rn f(w 4))(rn f(w 5))(rn f arg)(rn f B)ur(rn f D)(rn f V)(rename_formula f Z)).
 - lift more cfg conditions_rename.
 - exact(more _ cut).
 - exact(more _ depth).
 - lift more replace ArithmeticTypedEnvironmentSyntax.typing_rename.
 - lift more prior ArithmeticOriginalApplicationOccurrences.origin_ren.
 - lift more demand ArithmeticDevelopedCallerFormation.result_ren.
 - exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|exact shift].
 - exact(wm _ _ _ _ _ more actual).
 - exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|exact(and_left _ _ _ cod)].
 - intros K g L H ext form.
   change (derives K(form0(rename_parameters g(rename_parameters f(obs X)))(rn g(rn f N))(rn g(rn f E))(rn g(rn f a))
    (rn g(rn f(o 1)))(rn g(rn f(o 6)))(rn g(rn f(o 7)))(rn g(rn f T))(rn g(rn f(o 5)))L H)) in form.
   repeat rewrite rename_term_comp in form;rewrite ArithmeticCapturedBetaEndpoint.model_comp in form.
   unfold rr;repeat rewrite rename_term_comp;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   exact(go K _ L H(join _ _ _ _ _ more ext)form).
Qed.
End ArithmeticDevelopedRootProductSquare.
Print Assumptions ArithmeticDevelopedRootProductSquare.at_rows.
Print Assumptions ArithmeticDevelopedRootProductSquare.at_firing.
