(** Compute the substitution of the original caller's product at its
    actual cutoff. The weakening identifies the computed value with
    the callee product. Both components are normal at their own depths. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingScopes ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticRankStampNodes ArithmeticModelCarrier ArithmeticFusedZeroSelection ArithmeticFusedZeroHead ArithmeticFusedMarkedCalleeHistory
 ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedMarkedCallerReturn
 ArithmeticTermTowerBounds ArithmeticFusedPathDeclarationSquarePrice ArithmeticProjectedRawInput ArithmeticDevelopedCertifiedShift
 ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticCapturedBetaEndpoint.
Module ArithmeticDevelopedRestoredClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation pi:=(binary TPi). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation cost:=ArithmeticFusedSymbolicDeclarationRead.room. Local Abbreviation covers:=ArithmeticFusedMarkedCallerReturn.covers.
Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation link:=ArithmeticDevelopedCertifiedShift.witnessed.
Local Abbreviation raw M op xs:=(fact(syntax_table M)(Succ(syntax_bound M))op xs). Local Abbreviation scoped:=ArithmeticProjectedRawInput.scoped.
Local Ltac equal_fields:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition product M n k x U V A B:=And(raw M Substitute[k;x;pi U V;pi A B])(And(nf M n A)(nf M(Succ n)B)).
Lemma product_ren M n k x U V A B f:rename_formula f(product M n k x U V A B)=
 product(rename_parameters f M)(rn f n)(rn f k)(rn f x)(rn f U)(rn f V)(rn f A)(rn f B).
Proof. unfold product;cbn[rename_formula];rewrite fact_rename,!ArithmeticHereditaryNormalSyntax.normal_rename;cbn[map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma term_scopes G P M n D t T (mp:derives G(conditions P))(mm:derives G(conditions M))(cover:derives G(covers M P))(typed:derives G(ty P n D t T)):derives G(And(raw M Scope[n;t])(raw M Scope[n;T])).
Proof.
 eapply and_right;eapply(ArithmeticTypingScopes.typing_scopes G (normal_bound P)(syntax_bound P)(syntax_bound M)(normal_bound M)(syntax_table P)(syntax_table M)(normal_table P)(normal_table M)n D t T);
 [eapply transitive with(t:=cost P);[unfold cost;ArithmeticFusedZeroSelection.pick|exact(and_left _ _ _ cover)]|
  eapply transitive with(t:=cost P);[unfold cost;ArithmeticFusedZeroSelection.pick|exact(and_right _ _ _ cover)]|
  exact(original_model _ _ mp)|exact(original_model _ _ mm)|exact(normal_model _ _ mp)|exact(normal_model _ _ mm)|exact typed].
Defined.
Theorem restore G P M n k D E x op U V A B
 (mp:derives G(conditions P))(mm:derives G(conditions M))(wide:derives G(covers M P))(cash:derives G(radius(normal_bound P)M))
 (replace:derives G(ty P n D x(pi A B)))(operator:derives G(ty P(Succ n)E op(pi U V)))(cut:derives G(Le k n))
 (wk:derives G(link k(pi A B)(pi U V))):derives G(product M n k x U V A B).
Proof.
 pose(nx:=ArithmeticRankStampNodes.visible G P n D x(pi A B)0 replace).
 pose(xs:=ArithmeticRankStampNodes.visible G P n D x(pi A B)2 replace).
 pose(sz:=ArithmeticRankStampNodes.visible G P(Succ n)E op(pi U V)3 operator).
 pose(nf0:=ArithmeticFusedMarkedCalleeHistory.classifier_normal G P M n D x(pi A B)mp mm(and_left _ _ _ wide)(and_right _ _ _ wide)replace).
 apply and_intro;[|apply and_intro;[exact(ArithmeticFusedZeroHead.first G M ArithmeticBinaryConstructors.PiNode n A B mm nf0)|exact(ArithmeticFusedZeroHead.second G M ArithmeticBinaryConstructors.PiNode n A B mm nf0)]].
 eapply(ArithmeticProjectedRawInput.observe G(normal_bound P)n k x(pi U V)_ ltac:(exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|exact(and_left _ _ _ (term_scopes G P M n D x(pi A B)mp mm wide replace))])
   ltac:(exists(syntax_bound M),(syntax_table M);split;[exact(original_model _ _ mm)|exact(and_right _ _ _ (term_scopes G P M(Succ n)E op(pi U V)mp mm wide operator))])cut nx xs sz).
 intros J f y more [R model0 step scope0 bound];rewrite fact_rename;cbn[map];rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(more _ wk)as wk0;rewrite ArithmeticDevelopedCertifiedShift.witness_ren,!ArithmeticBinaryConstructors.binary_rename in wk0.
 rewrite ArithmeticBinaryConstructors.binary_rename in step.
 pose(eq0:=ArithmeticDevelopedCertifiedShift.cancel J(rn f k)(pi(rn f A)(rn f B))(pi(rn f U)(rn f V))_ R(rn f x)y wk0 model0 step).
 pose proof(more _ cash)as fee;rewrite ArithmeticFusedPathDeclarationSquarePrice.radius_ren in fee.
 eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[apply(ArithmeticTermTowerBounds.height_monotone 153 3413);lia|exact(and_left _ _ _ fee)]|exact model0|
  exact(original_model _ _ ltac:(lift more mm conditions_rename))|eapply ArithmeticFactTransport.transport;[|exact step];equal_fields].
Qed.
Definition supply G P Z (go:forall J f M,mv G J f->derives J(conditions M)->derives J(covers M(rename_parameters f P))->
 derives J(radius(normal_bound(rename_parameters f P))M)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(w:=Add(cost P)(it 3413(normal_bound P))).
 eapply(ArithmeticSourceModelWitnesses.with_model G w);intros J f R N T H more _ _ _ _ cfg.
 pose(M:=ArithmeticTypedModelSyntax.instance(rn f w)R N T H).
 pose proof(more _ (ArithmeticAdditionCancellation.extend_right G(cost P)(it 3413(normal_bound P))))as left.
 pose proof(more _ (ArithmeticDigitBounds.extend_left G(cost P)(it 3413(normal_bound P))))as right.
 change(derives J(Le(rn f(cost P))(rn f w)))in left;rewrite ArithmeticFusedSymbolicDeclarationRead.room_ren in left.
 change(derives J(Le(rn f(it 3413(normal_bound P)))(rn f w)))in right;rewrite ArithmeticTermTowerBounds.iterate_rename in right.
 eapply(go J f M more cfg);apply and_intro;eapply transitive;[exact left|apply ArithmeticTypedModelSyntax.syntax_cover|exact left|apply ArithmeticTypedModelSyntax.normal_cover|
 exact right|apply ArithmeticTypedModelSyntax.syntax_cover|exact right|apply ArithmeticTypedModelSyntax.normal_cover].
Qed.
End ArithmeticDevelopedRestoredClassifier.
Print Assumptions ArithmeticDevelopedRestoredClassifier.restore.
