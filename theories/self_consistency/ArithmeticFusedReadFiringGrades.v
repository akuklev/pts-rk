(** A real conversion in the read of the copied application forces the
    strict domain grade of its original occurrence. The read can enter
    its operator first, before any physical lambda digit is supplied. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import EAProofTactics StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticFusedBinderOperatorOrigin ArithmeticFusedVariableSpineWeak ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticFusedOccurrenceCopyVariableSpine ArithmeticFusedPathDeclarationProductRanks ArithmeticFusedOperandScene ArithmeticTypingRowDescent
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedSymbolicOffsetRoot ArithmeticTypedSourcePackets ArithmeticCapturedInnerReadCases
 ArithmeticCapturedApplicationRead ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationProductWindow ArithmeticTypedSourceTransfer
 ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticTreeDeductions
 ArithmeticSourceModelWitnesses ArithmeticArgumentPruning ArithmeticTypedProductGrades ArithmeticNeutralSpineGrade.
Module ArithmeticFusedReadFiringGrades.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds EAProofTactics.ProjectField EAProofTactics.TransportLift.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert.
Local Abbreviation weak Q n t d u:=(ArithmeticNormalizedFacts.fact(normal_table Q)(Succ(normal_bound Q))ArithmeticNormalizedProgram.WeakTarget[n;t;d;u]).
Local Abbreviation paid:=ArithmeticFusedBinderOperatorOrigin.paid. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation sup:=ArithmeticFusedPathDeclarationProductRanks.resources. Local Abbreviation place:=ArithmeticFusedOperandScene.scene.
Local Abbreviation mix:=ArithmeticFusedPathDeclarationApplicationSource.mixture. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation raw K k u t x:=(fact(syntax_table K)(Succ(syntax_bound K))Substitute[k;u;t;x]).
Local Abbreviation seen:=ArithmeticCapturedInnerReadCases.result. Local Abbreviation neutral:=ArithmeticCapturedInnerReadCases.Neutral.

Lemma signed_choice G Q K N F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr B
 (M:=dst F T R)(rs:sup G Q K N F T R budget v r)(scene:derives G(place Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (normal:derives G(nf N(Succ n)(app f a)))(src:derives G(mix Q N j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (sub:derives G(raw K k u f fr))(cap:derives G(Le fr B)):derives G(Or(paid M n C X av bv(r 8))(inert B fr)).
Proof.
 pose(cfg:=ArithmeticFusedPathDeclarationProductRanks.ready rs). pose(mm:=and_left _ _ _ (and_right _ _ _ cfg)).
 pose(bounds:=ArithmeticFusedPathDeclarationProductRanks.ksize rs). pose(room:=ArithmeticFusedPathDeclarationProductRanks.paid rs).
 eapply(ArithmeticFusedBinderOperatorOrigin.at_copy G Q K N F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr B rs scene fit normal src);[|exact cap].
 eapply ArithmeticModelCarrier.original_fact;[|exact(original_model _ _ (ArithmeticFusedPathDeclarationProductRanks.compact rs))|exact(original_model _ _ mm)|exact sub].
 eapply transitive;[exact(and_left _ _ _ bounds)|eapply transitive;[apply(height_monotone 1150 3413);lia|exact(and_left _ _ _ room)]].
Qed.

Lemma conversion G K D n fr ar w t A (mk:derives G(conditions K))(choice:derives G(Or A(inert D fr)))
 (bound:derives G(Le(app fr ar)D))(edge:derives G(weak K n(app fr ar)w t)):derives G A.
Proof.
 eapply or_elim;[exact choice|apply here|apply false_elim].
 eapply ArithmeticFusedVariableSpineWeak.no_weak;[apply under;exact mk| |apply under;exact edge].
 eapply ArithmeticFusedOccurrenceCopySpineClosed.application;[apply under;exact bound|apply here].
Qed.

Lemma converted G K D n fr ar h y w kind A (mk:derives G(conditions K))(choice:derives G(Or A(inert D fr)))
 (tag:kind<>neutral)(at0:derives G(seen kind K n fr ar h y w)):derives G A.
Proof.
 destruct kind;[contradiction| |];eapply or_elim;[exact choice|apply here|apply false_elim|exact choice|apply here|apply false_elim].
 - match goal with |-derives (?I::?J) _=>pose(sp:=here J I);pose(hit:=under J I _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ at0))))end.
   eapply(ArithmeticFusedOccurrenceCopySpineClosed.fresh _ D Bot);intros J f Z m price table.
   pose proof(m _ hit)as eq;cbn[rename_formula]in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq.
   eapply ArithmeticFusedOccurrenceCopySpineClosed.no_lambda_row;[exact table|eapply ArithmeticFusedOccurrenceCopyVariableSpine.change;
    [exact eq|eapply ArithmeticFusedOccurrenceCopySpineClosed.at_table;[exact price|exact table|lift m sp ArithmeticFusedOccurrenceCopySpineClosed.inert_ren]]].
 - eapply ArithmeticFusedVariableSpineWeak.no_weak;[apply under;exact mk|apply here|apply under;field at0].
Qed.

Theorem at_read G Q K N F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr ar h y w kind
 (rs:sup G Q K N F T R budget v r)(scene:derives G(place Q F v r n k C D u))(fit:derives G(Le j(low Q)))
 (normal:derives G(nf N(Succ n)(app f a)))(src:derives G(mix Q N j(Succ n)C f a X U V ca av cb bv tr hc ha))
 (sub:derives G(raw K k u f fr))(tag:kind<>neutral)(at0:derives G(seen kind K n fr ar h y w)):
 derives G(paid(dst F T R)n C X av bv(r 8)).
Proof.
 eapply(converted G K fr n fr ar h y w kind _ (ArithmeticFusedPathDeclarationProductRanks.compact rs));[|exact tag|exact at0].
 eapply(signed_choice G Q K N F T R budget v r n k C D u j f a X U V ca av cb bv tr hc ha fr fr rs scene fit normal src sub);apply reflexive.
Qed.

Theorem product G K n fr ar d left right A (mk:derives G(conditions K))(choice:derives G(Or A(inert(app fr ar)fr)))
 (rd:derives G(read K n(app fr ar)d(pi left right))):derives G A.
Proof.
 eapply(ArithmeticCapturedApplicationRead.observe G K n fr ar d(pi left right)A mk rd).
 - intros J g df da f a m eq _ _ _. rewrite ArithmeticBinaryConstructors.binary_rename in eq;apply false_elim.
   eapply ArithmeticTreeDeductions.unary_distinct;[|exact eq];discriminate.
 - intros J g w h t m _ step _. pose proof(m _ choice)as fork;cbn[rename_formula]in fork;rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren,ArithmeticBinaryConstructors.binary_rename in fork.
   eapply conversion;[lift m mk conditions_rename|exact fork|apply reflexive|exact step].
Qed.
End ArithmeticFusedReadFiringGrades.
Print Assumptions ArithmeticFusedReadFiringGrades.at_read.
Print Assumptions ArithmeticFusedReadFiringGrades.product.
